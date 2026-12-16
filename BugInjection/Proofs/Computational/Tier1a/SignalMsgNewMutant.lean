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
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMac
public import BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant
public import BugInjection.Proofs.Computational.Tier1a.SignalMsgNewCommon
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.ProtoSignalMsgNewDecomp
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Specifications.LibsignalSignalMessage

/-!
# Parameterized `SignalMessage::new` Bridge (`SignalMsgNewMutant`)

Lifts ANY mutant `SignalMessage::compute_mac` contract (`computeMacSpecOf` with
an 8-byte MAC function `macFn` valid on non-empty messages `1 ≤ msg.length`)
through the unchanged `ProtoSignalMsgNewDecomp` (`signalMessageNewAtom`),
yielding `OtrEncryptMutant.signalMessageNewCallSpecOf` with zero `Protocol*Ctx`
or `ProtocolPlacementCore` dependencies.

Serves `Natural/Bug25` (combined with `Bug25ComputeMac` and `OtrEncryptMutant`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false
set_option maxRecDepth 10000

namespace BugInjection.Proofs.Computational.Tier1a.SignalMsgNewMutant

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CodeAtomLoaded Dfrac Entails SepPersistent SepProp emp ptsTo
  ptsToU128 ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsToUninit_add ptsTo_append
  ptsTo_uninit_of_full pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_emp sepConj_mono_left sepExists sepExists_elim sepExists_intro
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
  IdentityKey PublicKey SignalMessage serializeContent versionByte
)
open CryptoVerification.LibsignalProtoCodec (
  encodeBytesField encodeUint32Field protoSignalCodec
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open CryptoVerification.LibsignalTripleRatchetRepr (UuidParser uuidTryParse)
open LibsignalBinary.Generated.Protocol (
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtomId
  rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt ProtocolAddressOwn PublicKeyAt SignalMessageResultOwn
  vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSpec publicKeySerializeSym
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn prostEncodeVarintCapSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  OptU32WordAt OptWireVecSlotAt ProtoWireSignalMessageAt
  ProtoWireSignalMessageHdr protoWireSignalMessageEncodedLen
  wireSignalMessageEncodedLenSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg1 (
  OtrAddressesOwn SerializeAddressesPost serializeAddressesSpec
  serializeProtocolAddresses
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (
  computeMacPhysAfter computeMacSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  encodeBytesField_eq_spqr encodeUint32Field_eq_spqr mallocSlotsCost_le_32
  signalMessageNewAtom signalMessageNewPhysNeed vecU8CapOwn_close_copy
  vecU8CapOwn_close_push1 vecU8CapOwn_open_copy vecU8CapOwn_open_push1
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5d (smNewSlotsNeed)
open BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMac (
  computeMacSpecOf
)
open BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant (
  signalMessageNewCallSpecOf
)
open BugInjection.Proofs.Computational.Tier1a.SignalMsgNewCommon
open VDec.IR (CalleeEnv IRReaches Val)
open VDec.Lift (
  abiCallSpec allBlockIn64_withMaxCalleeStack calleeAbiEnvTail_ofList
  calleeEntryOkTail_data calleeEntryOk_abi calleeEntryOk_abi_atom
  calleeEnvOfList checkFnDecompiled_withMaxCalleeStack
  liftFnAtom_sound_alloca_tail_stack
)
open GeneratedLean.VDec.ProtoSignalMsgNewDecomp (
  protoSignalMsgNewHints protoSignalMsgNewIR protoSignalMsgNewMachCFG
  protoSignalMsgNew_all64 protoSignalMsgNew_decompiled
  protoSignalMsgNew_ir_0 protoSignalMsgNew_ir_1 protoSignalMsgNew_ir_2
  protoSignalMsgNew_ir_3 protoSignalMsgNew_ir_4 protoSignalMsgNew_ir_5
  protoSignalMsgNew_ir_6 protoSignalMsgNew_ir_7 protoSignalMsgNew_ir_8
  protoSignalMsgNew_ir_9 protoSignalMsgNew_ir_10 protoSignalMsgNew_ir_11
  protoSignalMsgNew_ir_14 protoSignalMsgNew_ir_15 protoSignalMsgNew_ir_16
  protoSignalMsgNew_ir_17 protoSignalMsgNew_ir_18 protoSignalMsgNew_ir_19
  protoSignalMsgNew_ir_20 protoSignalMsgNew_ir_21 protoSignalMsgNew_ir_22
  protoSignalMsgNew_ir_23 protoSignalMsgNew_ir_24 protoSignalMsgNew_ir_25
  protoSignalMsgNew_ir_26 protoSignalMsgNew_ir_27 protoSignalMsgNew_ir_28
  protoSignalMsgNew_ir_29 protoSignalMsgNew_ir_30 protoSignalMsgNew_ir_31
  protoSignalMsgNew_ir_32 protoSignalMsgNew_ir_33 protoSignalMsgNew_ir_34
  protoSignalMsgNew_ir_35 protoSignalMsgNew_ir_36 protoSignalMsgNew_ir_37
  protoSignalMsgNew_ir_38 protoSignalMsgNew_ir_39 protoSignalMsgNew_ir_40
  protoSignalMsgNew_ir_41 protoSignalMsgNew_ir_43 protoSignalMsgNew_ir_44
  protoSignalMsgNew_ir_45 protoSignalMsgNew_ir_46 protoSignalMsgNew_ir_47
  protoSignalMsgNew_ir_48 protoSignalMsgNew_ir_62 protoSignalMsgNew_ir_63
  protoSignalMsgNew_ir_64 protoSignalMsgNew_ir_66 protoSignalMsgNew_ir_67
  protoSignalMsgNew_ir_68 protoSignalMsgNew_ir_69 protoSignalMsgNew_ir_70
  protoSignalMsgNew_ir_71 protoSignalMsgNew_ir_72 protoSignalMsgNew_ir_73
)

/-- Parameterized `SignalMessage::new` model with custom MAC function `macFn`. -/
def smNewOfMac
    (macFn : IdentityKey → IdentityKey → BitVec 256 → List (BitVec 8) →
      List (BitVec 8))
    (ver : BitVec 8) (macKey : BitVec 256)
    (serializedAddrs : Option (List (BitVec 8))) (srk : PublicKey)
    (counter prevCounter : BitVec 32) (ct : List (BitVec 8))
    (localIk remoteIk : IdentityKey) (pqMsg : List (BitVec 8)) :
    SignalMessage × Option (List (BitVec 8)) :=
  let content := serializeContent protoSignalCodec ver srk counter prevCounter
    ct pqMsg serializedAddrs
  let mac := macFn localIk remoteIk macKey content
  ({ messageVersion := ver
     senderRatchetKey := srk
     counter := counter
     previousCounter := prevCounter
     ciphertext := ct
     pqRatchet := pqMsg
     addresses := serializedAddrs
     serialized := content ++ mac },
   serializedAddrs)

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

/-! ## 1. Address Precondition, Budget Adapters, & Callee Environment -/

def ValidOtrAddrOwn (block : BitVec 64 → Nat → SepProp)
    (uuidParse : UuidParser)
    (localAddrOptPtr remoteAddrPtr : BitVec 64)
    (serializedAddrs : Option (List (BitVec 8))) (addrOwn : SepProp) : Prop :=
  (localAddrOptPtr = 0#64 ∧ serializedAddrs = none ∧ addrOwn = emp) ∨
  (localAddrOptPtr ≠ 0#64 ∧
    ∃ (dqL dqR : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 32),
      serializedAddrs = serializeProtocolAddresses uuidParse lName lDev rName rDev ∧
      addrOwn = (ProtocolAddressOwn block localAddrOptPtr dqL lName lDev ∗
        ProtocolAddressOwn block remoteAddrPtr dqR rName rDev)) ∨
  addrOwn = OtrAddressesOwn block uuidParse localAddrOptPtr remoteAddrPtr
    serializedAddrs

private abbrev addrPhysOf (a : Bool) : Nat := if a then mallocPhysCost 36 else 0
private abbrev addrSlotsOf (a : Bool) : Nat := if a then mallocSlotsCost 36 else 0

private theorem addrPhysOf_le (a : Bool) : addrPhysOf a ≤ 1081344 := by
  cases a <;> decide

private theorem addrSlotsOf_le (a : Bool) : addrSlotsOf a ≤ 32 := by
  cases a
  · decide
  · exact mallocSlotsCost_le_32 36

private def smNewMutCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (macFn : IdentityKey → IdentityKey → BitVec 256 → List (BitVec 8) →
      List (BitVec 8))
    (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl protoSignalMsgNewMachCFG.symSigs [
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
        (computeMacSpecOf macFn (fun bs => 1 ≤ bs.length) m sretPtr sIkPtr
          rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa),
    fun s => ∃ sretPtr sPtr rPtr dqS dqR sName rName sDev rDev pa sa,
      s = abiCallSpec 3 0
        (serializeAddressesSpec m sretPtr sPtr rPtr dqS dqR sName rName sDev
          rDev pa sa),
    fun s => ∃ ptr dq hdr,
      s = abiCallSpec 1 1 (wireSignalMessageEncodedLenSpec ptr dq hdr)
  ]

private theorem sm_new_mut_callees_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (macFn : IdentityKey → IdentityKey → BitVec 256 → List (BitVec 8) →
      List (BitVec 8))
    (m : MallocngIface onExit pl)
    (hnoVen : ∀ off, pl.veneerAt signalMessageNewAtom.id off = none)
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
        (computeMacSpecOf macFn (fun bs => 1 ≤ bs.length) m sretPtr sIkPtr
          rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa))
    (hserAddr : ∀ sretPtr sPtr rPtr dqS dqR sName rName sDev rDev pa sa,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtomId)
        ctx
        (serializeAddressesSpec m sretPtr sPtr rPtr dqS dqR sName rName sDev
          rDev pa sa))
    (hencLen : ∀ ptr dq hdr,
      AbiCallOk onExit
        (pl.atomAddr
          rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId)
        ctx (wireSignalMessageEncodedLenSpec ptr dq hdr)) :
    VDec.Lift.CalleeAbiEnvTail onExit signalMessageNewAtom pl ctx
      (smNewStackNeed m - 416) (416 + (smNewStackNeed m - 416))
      protoSignalMsgNewMachCFG.symSigs (smNewMutCallees macFn m)
      protoSignalMsgNewMachCFG.sretSyms := by
  obtain ⟨hleTail, halloc_stk, hfree_stk, _, hser_stk, hmac_stk, hpk_stk, h64_stk⟩ :=
    smNew_stackNeed_bounds m 416 (by decide)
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
      fun _ ⟨dq, srcBs, hs⟩ => ⟨_, hs, {},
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
      fun _ ⟨sretPtr, sPtr, rPtr, dqS, dqR, sName, rName, sDev, rDev, pa, sa,
          hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, hser_stk,
        hserAddr sretPtr sPtr rPtr dqS dqR sName rName sDev rDev pa sa⟩).toTail hleTail
  | 10 =>
    cases h
    exact (calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨ptr, dq, hdr, hs⟩ => ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
        by dsimp [wireSignalMessageEncodedLenSpec]; omega,
        hencLen ptr dq hdr⟩).toTail hleTail
  | _ + 11 => cases h

/-! ## 2. Staged VDec Proof Context & Flat Phase Lemmas -/

attribute [local irreducible]
  smNewOfMac serializeContent protoSignalCodec signalMessageNewPhysNeed

private structure SmNewMutCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} where
  macFn : IdentityKey → IdentityKey → BitVec 256 → List (BitVec 8) → List (BitVec 8)
  hmacLen8 : ∀ sIk rIk mk msg, (macFn sIk rIk mk msg).length = 8
  m : MallocngIface onExit pl
  ab : VDec.IR.AllocaId → BitVec 64
  macKeyPtr : BitVec 64
  localAddrOptPtr : BitVec 64
  remoteAddrPtr : BitVec 64
  srkPtr : BitVec 64
  ctPtr : BitVec 64
  localIkPtr : BitVec 64
  remoteIkPtr : BitVec 64
  pqMsgPtr : BitVec 64
  sretPtr : BitVec 64
  dqMac : Dfrac
  dqSrk : Dfrac
  dqCt : Dfrac
  dqLik : Dfrac
  dqRik : Dfrac
  dqPq : Dfrac
  ver : BitVec 8
  macKey : BitVec 256
  addrOwn : SepProp
  serializedAddrs : Option (List (BitVec 8))
  srk : PublicKey
  counter : BitVec 32
  prevCounter : BitVec 32
  ct : List (BitVec 8)
  pqMsg : List (BitVec 8)
  localIk : IdentityKey
  remoteIk : IdentityKey
  physAvail : Nat
  slotsAvail : Nat
  hmacNw : macKeyPtr.toNat + 32 ≤ 2 ^ 64
  hctNw : ctPtr.toNat + ct.length ≤ 2 ^ 64
  hpqNw : pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64
  hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64
  hlenMax : ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ
  hphys : signalMessageNewPhysNeed ct.length pqMsg.length ≤ physAvail
  hslots : smNewSlotsNeed ≤ slotsAvail
  hab0_bd : (ab 0).toNat + 288 ≤ 2 ^ 64

private abbrev SmNewMutCtx.smPair {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl) : SignalMessage × Option (List (BitVec 8)) :=
  smNewOfMac c.macFn c.ver c.macKey c.serializedAddrs c.srk c.counter c.prevCounter
    c.ct c.localIk c.remoteIk c.pqMsg

private abbrev SmNewMutCtx.roFrame {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl) : SepProp :=
  ptsTo c.macKeyPtr c.dqMac (keyToBytes32 c.macKey) ∗ c.addrOwn ∗
  PublicKeyAt c.srkPtr c.dqSrk c.srk ∗ ptsTo c.ctPtr c.dqCt c.ct ∗
  IdentityKeyAt c.localIkPtr c.dqLik c.localIk ∗
  IdentityKeyAt c.remoteIkPtr c.dqRik c.remoteIk ∗
  ptsTo c.pqMsgPtr c.dqPq c.pqMsg

private abbrev SmNewMutCtx.ctOwn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl) (ptr : BitVec 64) : SepProp :=
  if c.ct.length = 0 then emp else ptsTo ptr .full c.ct ∗ c.m.Block ptr c.ct.length

private abbrev SmNewMutCtx.pqOwn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl) (ptr : BitVec 64) : SepProp :=
  if c.pqMsg.length = 0 then emp else ptsTo ptr .full c.pqMsg ∗ c.m.Block ptr c.pqMsg.length

private abbrev SmNewMutCtx.addrBuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl) (ptr : BitVec 64) : SepProp :=
  smNewOptAddrBufOwn c.m.Block 36 ptr c.serializedAddrs

private abbrev SmNewMutCtx.tailGoal {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl) : List Val → SepProp :=
  fun rv =>
    ⌜rv = []⌝ ∗ ∃ₛ pa' sa' : Nat,
      ⌜c.physAvail - signalMessageNewPhysNeed c.ct.length c.pqMsg.length ≤ pa' ∧
        c.slotsAvail - smNewSlotsNeed ≤ sa'⌝ ∗
      SignalMessageResultOwn c.m.Block c.sretPtr .full (.ok c.smPair) ∗
      ptsTo c.macKeyPtr c.dqMac (keyToBytes32 c.macKey) ∗ c.addrOwn ∗
      PublicKeyAt c.srkPtr c.dqSrk c.srk ∗ ptsTo c.ctPtr c.dqCt c.ct ∗
      IdentityKeyAt c.localIkPtr c.dqLik c.localIk ∗
      IdentityKeyAt c.remoteIkPtr c.dqRik c.remoteIk ∗
      ptsTo c.pqMsgPtr c.dqPq c.pqMsg ∗ c.m.Heap pa' sa'

private abbrev SmNewMutCtx.postGoal {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl) : List Val → SepProp :=
  fun rv => c.tailGoal rv ∗ VDec.IR.allocasUninit c.ab protoSignalMsgNewIR.allocas 0

private abbrev SmNewMutCtx.preStack0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl) : SepProp :=
  ptsToUninit (c.ab 0) 16 ∗
  ptsToU64 (c.ab 0 + 16#64) .full c.localIkPtr ∗
  ptsToU64 (c.ab 0 + 24#64) .full c.remoteIkPtr ∗
  ptsToU64 (c.ab 0 + 32#64) .full c.macKeyPtr ∗
  ptsToU64 (c.ab 0 + 40#64) .full 32#64 ∗
  ptsToUninit (c.ab 0 + 48#64) 4 ∗
  ptsToU32 (c.ab 0 + 52#64) .full (c.ver.zeroExtend 32) ∗
  ptsToU64 (c.ab 0 + 56#64) .full c.pqMsgPtr ∗
  ptsToUninit (c.ab 0 + 64#64) 8

private abbrev SmNewMutCtx.preAddrSlots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl) (addrCapWord addrBufPtr addrLenWord : BitVec 64) : SepProp :=
  ptsToU64 (c.ab 0 + 72#64) .full addrCapWord ∗
  ptsToU64 (c.ab 0 + 80#64) .full addrBufPtr ∗
  ptsToU64 (c.ab 0 + 88#64) .full addrLenWord ∗
  ptsToUninit (c.ab 0 + 96#64) 192

local macro "unfold_ctx" : tactic => `(tactic|
  dsimp only [SmNewMutCtx.roFrame, SmNewMutCtx.preStack0, SmNewMutCtx.preAddrSlots])

private theorem SmNewMutCtx.hmax63 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (_c : @SmNewMutCtx onExit pl) : MAX_MALLOC_REQ < 2 ^ 58 := by decide

private theorem SmNewMutCtx.hctMax {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl) : c.ct.length ≤ MAX_MALLOC_REQ := by
  have := c.hlenMax; omega

private theorem SmNewMutCtx.hpqMax {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl) : c.pqMsg.length ≤ MAX_MALLOC_REQ := by
  have := c.hlenMax; omega

private theorem SmNewMutCtx.hct63 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl) : c.ct.length < 2 ^ 63 := by
  have := c.hctMax; have := c.hmax63; omega

private theorem SmNewMutCtx.hpq63 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl) : c.pqMsg.length < 2 ^ 63 := by
  have := c.hpqMax; have := c.hmax63; omega

private theorem smMut_b73 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl) (pa' sa' : Nat)
    (hpa' : c.physAvail - signalMessageNewPhysNeed c.ct.length c.pqMsg.length ≤ pa')
    (hsa' : c.slotsAvail - smNewSlotsNeed ≤ sa') :
    IRReaches protoSignalMsgNewIR (smNewMutCallees c.macFn c.m) c.ab c.postGoal 73 []
      (ptsToUninit (c.ab 0) 288 ∗
        SignalMessageResultOwn c.m.Block c.sretPtr .full (.ok c.smPair) ∗
        c.roFrame ∗ c.m.Heap pa' sa')
      (tailPost := c.tailGoal) := by
  ir_blk protoSignalMsgNew_ir_73
  dsimp only [SmNewMutCtx.postGoal, SmNewMutCtx.tailGoal, VDec.IR.allocasUninit,
    protoSignalMsgNewIR]
  unfold_ctx
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pa'))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sa'))
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl))
  sep_cancel

-- Stage 4: B66..B73 — write 120B SignalMessage to sretPtr, free temp buffers
private theorem smMut_b66_sret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl)
    (rkPtr ctTmpPtr pqTmpPtr serPtr pqOutPtr ctOutPtr addrOutPtr
      addrOutLen pqCapWord : BitVec 64)
    (pa sa : Nat) (content : List (BitVec 8))
    (hcontent : content = serializeContent protoSignalCodec c.ver c.srk c.counter
      c.prevCounter c.ct c.pqMsg c.serializedAddrs)
    (hserLen63 : content.length + 8 < 2 ^ 63)
    (hrkNe : rkPtr ≠ 0#64) (_hrkBd : rkPtr.toNat + 33 ≤ 2 ^ 64)
    (hct0 : c.ct.length = 0 → ctTmpPtr = 1#64 ∧ ctOutPtr = 1#64)
    (hctNz : c.ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + c.ct.length ≤ 2 ^ 64 ∧
      ctOutPtr ≠ 0#64 ∧ ctOutPtr.toNat + c.ct.length ≤ 2 ^ 64)
    (hpq0 : c.pqMsg.length = 0 → pqCapWord = vecNoneNicheWord ∧ pqOutPtr = 1#64)
    (hpqNz : c.pqMsg.length ≠ 0 → pqCapWord = BitVec.ofNat 64 c.pqMsg.length ∧
      pqTmpPtr ≠ 0#64 ∧ pqTmpPtr.toNat + c.pqMsg.length ≤ 2 ^ 64 ∧
      pqOutPtr ≠ 0#64 ∧ pqOutPtr.toNat + c.pqMsg.length ≤ 2 ^ 64)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + (content.length + 8) ≤ 2 ^ 64)
    (ha0 : c.serializedAddrs = none → addrOutPtr = 0#64)
    (haSome : ∀ ab_, c.serializedAddrs = some ab_ → addrOutPtr ≠ 0#64 ∧
      addrOutPtr.toNat + 36 ≤ 2 ^ 64 ∧ ab_.length = 36 ∧ addrOutLen = 36#64)
    (hpa : c.physAvail - signalMessageNewPhysNeed c.ct.length c.pqMsg.length ≤ pa)
    (hsa : c.slotsAvail - smNewSlotsNeed ≤ sa) :
    IRReaches protoSignalMsgNewIR (smNewMutCallees c.macFn c.m) c.ab c.postGoal 66
      [.i64 c.sretPtr, .i64 (BitVec.ofNat 64 c.pqMsg.length), .i64 pqOutPtr, .i64 ctOutPtr,
       .i64 (BitVec.ofNat 64 c.ct.length), .i64 serPtr, .i64 (BitVec.ofNat 64 (content.length + 8)),
       .i64 addrOutPtr, .i64 addrOutLen, .i64 33#64, .i64 pqTmpPtr, .i64 rkPtr]
      (ptsToU64 (c.ab 0) .full (c.counter.zeroExtend 64 ||| (c.prevCounter.zeroExtend 64 <<< 32)) ∗
        ptsToU64 (c.ab 0 + 8#64) .full c.srkPtr ∗ ptsToUninit (c.ab 0 + 16#64) 24 ∗
        ptsToU64 (c.ab 0 + 40#64) .full ctTmpPtr ∗ ptsToUninit (c.ab 0 + 48#64) 4 ∗
        ptsToU32 (c.ab 0 + 52#64) .full (c.ver.zeroExtend 32) ∗ ptsToUninit (c.ab 0 + 56#64) 8 ∗
        ptsToU64 (c.ab 0 + 64#64) .full pqCapWord ∗ ptsToUninit (c.ab 0 + 72#64) 216 ∗
        ptsToUninit c.sretPtr 120 ∗ ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
        c.ctOwn ctTmpPtr ∗ c.pqOwn pqTmpPtr ∗ c.pqOwn pqOutPtr ∗ c.ctOwn ctOutPtr ∗
        ptsTo serPtr .full (content ++ c.macFn c.localIk c.remoteIk c.macKey content) ∗
        c.m.Block serPtr (content.length + 8) ∗ c.addrBuf addrOutPtr ∗ c.roFrame ∗
        c.m.Heap pa sa)
      (tailPost := c.tailGoal) := by
  have hab0_bd := c.hab0_bd
  unfold_ctx
  ir_alloca_split c.sretPtr, [8, 8, 8, 8, 8, 8, 8, 16, 16, 8, 8, 8, 1, 7]
  ir_materialize_uninit (c.sretPtr + 113#64), pad7, hpad7
  have hsrk32 : c.srk.bytes.toList.length = 32 := c.srk.bytes.toList_length
  ir_sep_rw [show PublicKeyAt c.srkPtr c.dqSrk c.srk =
    (⌜c.srkPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo c.srkPtr c.dqSrk c.srk.bytes.toList) from rfl]
  ir_pure_left hsrkBd
  ir_sep_rw [smNew_ptsTo_split32_2Q c.srkPtr c.dqSrk c.srk.bytes.toList hsrk32]
  ir_blk protoSignalMsgNew_ir_66
  rw [smNew_ver_trunc8_zext32]
  ir_branch hrk33
  · exfalso; revert hrk33; decide
  ir_sep_rw [← smNew_ptsTo_split32_2Q c.srkPtr c.dqSrk c.srk.bytes.toList hsrk32]
  ir_sep_rw [show (ptsToU128 (c.sretPtr + 56#64) .full (word128OfBytesLE c.srk.bytes.toList 0) ∗
      ptsToU128 (c.sretPtr + 72#64) .full (word128OfBytesLE c.srk.bytes.toList 16)) =
      ptsTo (c.sretPtr + 56#64) .full c.srk.bytes.toList by
    rw [smNew_ptsTo_split32_2Q (c.sretPtr + 56#64) .full c.srk.bytes.toList hsrk32,
      BitVec.add_assoc]; rfl]
  have hsm_eq : c.smPair = (
      { messageVersion := c.ver, senderRatchetKey := c.srk, counter := c.counter,
        previousCounter := c.prevCounter, ciphertext := c.ct, pqRatchet := c.pqMsg,
        addresses := c.serializedAddrs,
        serialized := content ++ c.macFn c.localIk c.remoteIk c.macKey content },
      c.serializedAddrs) := by
    dsimp only [SmNewMutCtx.smPair]; unfold smNewOfMac; rw [← hcontent]
  have hsm_own := smNew_pack_resultOwn c.m.Block c.sretPtr c.ver c.srk c.counter c.prevCounter
    c.ct c.pqMsg content (c.macFn c.localIk c.remoteIk c.macKey content)
    c.serializedAddrs 36 pqOutPtr ctOutPtr serPtr addrOutPtr addrOutLen pad7
    c.hsret120 hpad7 c.hct63 c.hpq63 hserLen63 (c.hmacLen8 _ _ _ _)
    (fun h => (hct0 h).2) (fun h => ⟨(hctNz h).2.2.1, (hctNz h).2.2.2⟩)
    (fun h => (hpq0 h).2) (fun h => ⟨(hpqNz h).2.2.2.1, (hpqNz h).2.2.2.2⟩)
    hserNe hserBd ha0
    (fun ab_ h => ⟨by decide, by decide, (haSome ab_ h).1, (haSome ab_ h).2.1,
      (haSome ab_ h).2.2.1, (haSome ab_ h).2.2.2⟩)
  rw [← hsm_eq] at hsm_own
  ir_sep_apply hsm_own
  ir_sep_apply (show ptsTo c.srkPtr c.dqSrk c.srk.bytes.toList ⊢ PublicKeyAt c.srkPtr c.dqSrk c.srk from
    pure_sepConj_intro_left hsrkBd Entails.rfl)
  -- B67: free srk.serialize (33 bytes)
  ir_blk protoSignalMsgNew_ir_67
  ir_sep_apply (show ptsTo rkPtr .full c.srk.serialize ⊢ |==> ptsToUninit rkPtr 33 by
    rw [show (33 : Nat) = c.srk.serialize.length from (smNew_pkSer_len c.srk).symm]
    exact ptsTo_uninit_of_full _ _)
  ir_call (freeBlockNoRefundSpec c.m.Heap c.m.Block rkPtr 33 pa sa c.m.freeStackNeed)
  ir_steps
  -- B68..B72: free ctTmpPtr (if non-empty) and pqTmpPtr (if non-empty)
  ir_blk protoSignalMsgNew_ir_68
  have hb70_pq : IRReaches protoSignalMsgNewIR (smNewMutCallees c.macFn c.m) c.ab c.postGoal 70
      [.i64 pqTmpPtr]
      (ptsToU64 (c.ab 0) .full (c.counter.zeroExtend 64 ||| (c.prevCounter.zeroExtend 64 <<< 32)) ∗
        ptsToU64 (c.ab 0 + 8#64) .full c.srkPtr ∗ ptsToUninit (c.ab 0 + 16#64) 24 ∗
        ptsToU64 (c.ab 0 + 40#64) .full ctTmpPtr ∗ ptsToUninit (c.ab 0 + 48#64) 4 ∗
        ptsToU32 (c.ab 0 + 52#64) .full (c.ver.zeroExtend 32) ∗ ptsToUninit (c.ab 0 + 56#64) 8 ∗
        ptsToU64 (c.ab 0 + 64#64) .full pqCapWord ∗ ptsToUninit (c.ab 0 + 72#64) 216 ∗
        c.pqOwn pqTmpPtr ∗ SignalMessageResultOwn c.m.Block c.sretPtr .full (.ok c.smPair) ∗
        c.roFrame ∗ c.m.Heap pa sa)
      (tailPost := c.tailGoal) := by
    ir_blk protoSignalMsgNew_ir_70
    by_cases hp0 : c.pqMsg.length = 0
    · rw [(hpq0 hp0).1]; simp only [SmNewMutCtx.pqOwn, hp0, ↓reduceIte]
      ir_branch hbpq
      · ir_alloca_reclaim (c.ab 0), 288
        exact IRReaches.conseq (by unfold_ctx; sep_cancel) (smMut_b73 c pa sa hpa hsa)
      · exfalso; revert hbpq; decide
    · obtain ⟨hcap_eq, hne, hbd, _, _⟩ := hpqNz hp0
      rw [hcap_eq]; simp only [SmNewMutCtx.pqOwn, hp0, ↓reduceIte]
      ir_branch hbpq
      · exfalso; rw [smNew_add_one_z_false c.pqMsg.length c.hpq63] at hbpq; cases hbpq
      ir_alloca_reclaim (c.ab 0), 288
      ir_blk protoSignalMsgNew_ir_71
      ir_sep_apply (ptsTo_uninit_of_full pqTmpPtr c.pqMsg)
      ir_blk protoSignalMsgNew_ir_72
      dsimp only [VDec.IR.wpTerm, VDec.IR.envGetList, VDec.IR.envGet, List.getD,
        protoSignalMsgNewIR, VDec.IR.allocasUninit]
      refine smNew_tail_dealloc_ok (callees := smNewMutCallees c.macFn c.m) (symId := 1)
        (SignalMessageResultOwn c.m.Block c.sretPtr .full (.ok c.smPair) ∗ c.roFrame)
        ⟨pqTmpPtr, c.pqMsg.length, pa, sa, rfl⟩ hne hpa hsa ?_ ?_
      · unfold_ctx; sep_cancel
      · intro _ _; unfold_ctx; sep_perm
  by_cases hc0 : c.ct.length = 0
  · simp only [SmNewMutCtx.ctOwn, hc0, ↓reduceIte]
    ir_branch hbct
    · exact IRReaches.conseq (by unfold_ctx; sep_cancel) hb70_pq
    · exfalso; simp at hbct
  · obtain ⟨hne, hbd, _, _⟩ := hctNz hc0
    simp only [SmNewMutCtx.ctOwn, hc0, ↓reduceIte]
    ir_branch hbct
    · exfalso; rw [smNew_ofNat_ne_zero c.ct.length c.hct63 hc0] at hbct; cases hbct
    ir_blk protoSignalMsgNew_ir_69
    ir_sep_apply (ptsTo_uninit_of_full ctTmpPtr c.ct)
    ir_call (freeBlockNoRefundSpec c.m.Heap c.m.Block ctTmpPtr c.ct.length pa sa c.m.freeStackNeed)
    ir_steps
    exact IRReaches.conseq (by unfold_ctx; sep_cancel) hb70_pq

-- Stage 3b: B46/B47/B63 -> B48/B64 -> B66 (clone final pqMsg & dispatch addr)
private theorem smMut_b46_pq_out {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl)
    (rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr addrCapWord addrLenWord pqCapWord
      ctOutPtr : BitVec 64)
    (pa2 sa2 : Nat) (content : List (BitVec 8))
    (hcontent : content = serializeContent protoSignalCodec c.ver c.srk c.counter
      c.prevCounter c.ct c.pqMsg c.serializedAddrs)
    (hserLen63 : content.length + 8 < 2 ^ 63)
    (hrkNe : rkPtr ≠ 0#64) (hrkBd : rkPtr.toNat + 33 ≤ 2 ^ 64)
    (hct0 : c.ct.length = 0 → ctTmpPtr = 1#64)
    (hctNz : c.ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + c.ct.length ≤ 2 ^ 64)
    (hco0 : c.ct.length = 0 → ctOutPtr = 1#64)
    (hcoNz : c.ct.length ≠ 0 → ctOutPtr ≠ 0#64 ∧ ctOutPtr.toNat + c.ct.length ≤ 2 ^ 64)
    (hpq0 : c.pqMsg.length = 0 → pqCapWord = vecNoneNicheWord)
    (hpqNz : c.pqMsg.length ≠ 0 → pqCapWord = BitVec.ofNat 64 c.pqMsg.length ∧
      pqTmpPtr ≠ 0#64 ∧ pqTmpPtr.toNat + c.pqMsg.length ≤ 2 ^ 64)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + (content.length + 8) ≤ 2 ^ 64)
    (ha0 : c.serializedAddrs = none → addrCapWord = vecNoneNicheWord)
    (haSome : ∀ ab_, c.serializedAddrs = some ab_ → addrCapWord = 36#64 ∧ addrBufPtr ≠ 0#64 ∧
      addrBufPtr.toNat + 36 ≤ 2 ^ 64 ∧ ab_.length = 36 ∧ addrLenWord = 36#64)
    (hpa_pq : mallocPhysCost c.pqMsg.length ≤ pa2)
    (hsa_pq : mallocSlotsCost c.pqMsg.length ≤ sa2)
    (hpa3 : c.physAvail - signalMessageNewPhysNeed c.ct.length c.pqMsg.length ≤
      pa2 - mallocPhysCost c.pqMsg.length)
    (hsa3 : c.slotsAvail - smNewSlotsNeed ≤ sa2 - mallocSlotsCost c.pqMsg.length) :
    let preP : SepProp :=
      ptsToU64 (c.ab 0) .full (c.counter.zeroExtend 64 ||| (c.prevCounter.zeroExtend 64 <<< 32)) ∗
      ptsToU64 (c.ab 0 + 8#64) .full c.srkPtr ∗ ptsToUninit (c.ab 0 + 16#64) 24 ∗
      ptsToU64 (c.ab 0 + 40#64) .full ctTmpPtr ∗ ptsToUninit (c.ab 0 + 48#64) 4 ∗
      ptsToU32 (c.ab 0 + 52#64) .full (c.ver.zeroExtend 32) ∗
      ptsToU64 (c.ab 0 + 56#64) .full c.pqMsgPtr ∗
      ptsToU64 (c.ab 0 + 64#64) .full pqCapWord ∗ ptsToUninit (c.ab 0 + 72#64) 104 ∗
      ptsToU64 (c.ab 0 + 176#64) .full addrBufPtr ∗
      ptsToU64 (c.ab 0 + 184#64) .full addrLenWord ∗
      ptsToUninit (c.ab 0 + 192#64) 96 ∗ ptsToUninit c.sretPtr 120 ∗
      ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
      c.ctOwn ctTmpPtr ∗ c.pqOwn pqTmpPtr ∗ c.ctOwn ctOutPtr ∗
      ptsTo serPtr .full (content ++ c.macFn c.localIk c.remoteIk c.macKey content) ∗
      c.m.Block serPtr (content.length + 8) ∗ c.addrBuf addrBufPtr ∗ c.roFrame ∗ c.m.Heap pa2 sa2
    (c.pqMsg.length ≠ 0 → IRReaches protoSignalMsgNewIR (smNewMutCallees c.macFn c.m) c.ab c.postGoal 46
      [.i64 (BitVec.ofNat 64 c.pqMsg.length), .i64 addrCapWord, .i64 c.sretPtr, .i64 ctOutPtr,
       .i64 (BitVec.ofNat 64 c.ct.length), .i64 serPtr, .i64 (BitVec.ofNat 64 (content.length + 8)),
       .i64 (word64OfBytesLE (c.macFn c.localIk c.remoteIk c.macKey content) 0),
       .i64 33#64, .i64 pqTmpPtr, .i64 rkPtr] preP (tailPost := c.tailGoal)) ∧
    (c.pqMsg.length = 0 → IRReaches protoSignalMsgNewIR (smNewMutCallees c.macFn c.m) c.ab c.postGoal 63
      [.i64 addrCapWord, .i64 c.sretPtr, .i64 (BitVec.ofNat 64 c.pqMsg.length), .i64 ctOutPtr,
       .i64 (BitVec.ofNat 64 c.ct.length), .i64 serPtr, .i64 (BitVec.ofNat 64 (content.length + 8)),
       .i64 (word64OfBytesLE (c.macFn c.localIk c.remoteIk c.macKey content) 0),
       .i64 33#64, .i64 pqTmpPtr, .i64 rkPtr] preP (tailPost := c.tailGoal)) := by
  intro preP
  have hab0_bd := c.hab0_bd; have hpqNw := c.hpqNw
  have hb64_none : ∀ (pqOutPtr junkWord : BitVec 64) (pa3 sa3 : Nat),
      c.serializedAddrs = none →
      (c.pqMsg.length = 0 → pqOutPtr = 1#64) →
      (c.pqMsg.length ≠ 0 → pqOutPtr ≠ 0#64 ∧ pqOutPtr.toNat + c.pqMsg.length ≤ 2 ^ 64) →
      c.physAvail - signalMessageNewPhysNeed c.ct.length c.pqMsg.length ≤ pa3 →
      c.slotsAvail - smNewSlotsNeed ≤ sa3 →
      IRReaches protoSignalMsgNewIR (smNewMutCallees c.macFn c.m) c.ab c.postGoal 64
        [.i64 c.sretPtr, .i64 (BitVec.ofNat 64 c.pqMsg.length), .i64 pqOutPtr, .i64 ctOutPtr,
         .i64 (BitVec.ofNat 64 c.ct.length), .i64 serPtr, .i64 (BitVec.ofNat 64 (content.length + 8)),
         .i64 junkWord, .i64 33#64, .i64 pqTmpPtr, .i64 rkPtr]
        (ptsToU64 (c.ab 0) .full (c.counter.zeroExtend 64 ||| (c.prevCounter.zeroExtend 64 <<< 32)) ∗
          ptsToU64 (c.ab 0 + 8#64) .full c.srkPtr ∗ ptsToUninit (c.ab 0 + 16#64) 24 ∗
          ptsToU64 (c.ab 0 + 40#64) .full ctTmpPtr ∗ ptsToUninit (c.ab 0 + 48#64) 4 ∗
          ptsToU32 (c.ab 0 + 52#64) .full (c.ver.zeroExtend 32) ∗ ptsToUninit (c.ab 0 + 56#64) 8 ∗
          ptsToU64 (c.ab 0 + 64#64) .full pqCapWord ∗ ptsToUninit (c.ab 0 + 72#64) 216 ∗
          ptsToUninit c.sretPtr 120 ∗ ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
          c.ctOwn ctTmpPtr ∗ c.pqOwn pqTmpPtr ∗ c.pqOwn pqOutPtr ∗ c.ctOwn ctOutPtr ∗
          ptsTo serPtr .full (content ++ c.macFn c.localIk c.remoteIk c.macKey content) ∗
          c.m.Block serPtr (content.length + 8) ∗ c.addrBuf addrBufPtr ∗ c.roFrame ∗ c.m.Heap pa3 sa3)
        (tailPost := c.tailGoal) := by
    intro pqOutPtr junkWord pa3 sa3 hnone hpo0 hpoNz hpa3' hsa3'
    ir_blk protoSignalMsgNew_ir_64
    exact IRReaches.conseq (by simp only [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, hnone]; sep_cancel)
      (smMut_b66_sret c rkPtr ctTmpPtr pqTmpPtr serPtr pqOutPtr ctOutPtr 0#64 junkWord
        pqCapWord pa3 sa3 content hcontent hserLen63 hrkNe hrkBd
        (fun h => ⟨hct0 h, hco0 h⟩)
        (fun h => ⟨(hctNz h).1, (hctNz h).2, (hcoNz h).1, (hcoNz h).2⟩)
        (fun h => ⟨hpq0 h, hpo0 h⟩)
        (fun h => ⟨(hpqNz h).1, (hpqNz h).2.1, (hpqNz h).2.2, (hpoNz h).1, (hpoNz h).2⟩)
        hserNe hserBd (fun _ => rfl) (fun _ hs => by rw [hnone] at hs; cases hs) hpa3' hsa3')
  have hb48_some : ∀ (pqOutPtr : BitVec 64) (pa3 sa3 : Nat) (ab_ : List (BitVec 8)),
      c.serializedAddrs = some ab_ →
      (c.pqMsg.length = 0 → pqOutPtr = 1#64) →
      (c.pqMsg.length ≠ 0 → pqOutPtr ≠ 0#64 ∧ pqOutPtr.toNat + c.pqMsg.length ≤ 2 ^ 64) →
      c.physAvail - signalMessageNewPhysNeed c.ct.length c.pqMsg.length ≤ pa3 →
      c.slotsAvail - smNewSlotsNeed ≤ sa3 →
      IRReaches protoSignalMsgNewIR (smNewMutCallees c.macFn c.m) c.ab c.postGoal 48
        [.i64 addrCapWord, .i64 c.sretPtr, .i64 (BitVec.ofNat 64 c.pqMsg.length), .i64 pqOutPtr,
         .i64 ctOutPtr, .i64 (BitVec.ofNat 64 c.ct.length), .i64 serPtr,
         .i64 (BitVec.ofNat 64 (content.length + 8)), .i64 33#64, .i64 pqTmpPtr, .i64 rkPtr]
        (ptsToU64 (c.ab 0) .full (c.counter.zeroExtend 64 ||| (c.prevCounter.zeroExtend 64 <<< 32)) ∗
          ptsToU64 (c.ab 0 + 8#64) .full c.srkPtr ∗ ptsToUninit (c.ab 0 + 16#64) 24 ∗
          ptsToU64 (c.ab 0 + 40#64) .full ctTmpPtr ∗ ptsToUninit (c.ab 0 + 48#64) 4 ∗
          ptsToU32 (c.ab 0 + 52#64) .full (c.ver.zeroExtend 32) ∗ ptsToUninit (c.ab 0 + 56#64) 8 ∗
          ptsToU64 (c.ab 0 + 64#64) .full pqCapWord ∗ ptsToUninit (c.ab 0 + 72#64) 104 ∗
          ptsToU64 (c.ab 0 + 176#64) .full addrBufPtr ∗
          ptsToU64 (c.ab 0 + 184#64) .full addrLenWord ∗
          ptsToUninit (c.ab 0 + 192#64) 96 ∗ ptsToUninit c.sretPtr 120 ∗
          ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
          c.ctOwn ctTmpPtr ∗ c.pqOwn pqTmpPtr ∗ c.pqOwn pqOutPtr ∗ c.ctOwn ctOutPtr ∗
          ptsTo serPtr .full (content ++ c.macFn c.localIk c.remoteIk c.macKey content) ∗
          c.m.Block serPtr (content.length + 8) ∗ c.addrBuf addrBufPtr ∗ c.roFrame ∗ c.m.Heap pa3 sa3)
        (tailPost := c.tailGoal) := by
    intro pqOutPtr pa3 sa3 ab_ hsome hpo0 hpoNz hpa3' hsa3'
    obtain ⟨hacap, _, _, _, halen⟩ := haSome ab_ hsome
    rw [hacap, halen]
    ir_blk protoSignalMsgNew_ir_48
    ir_branch haddr_re
    swap; · exfalso; revert haddr_re; decide
    ir_alloca_reclaim (c.ab 0 + 72#64), 216
    exact IRReaches.conseq (by sep_cancel)
      (smMut_b66_sret c rkPtr ctTmpPtr pqTmpPtr serPtr pqOutPtr ctOutPtr addrBufPtr 36#64
        pqCapWord pa3 sa3 content hcontent hserLen63 hrkNe hrkBd
        (fun h => ⟨hct0 h, hco0 h⟩)
        (fun h => ⟨(hctNz h).1, (hctNz h).2, (hcoNz h).1, (hcoNz h).2⟩)
        (fun h => ⟨hpq0 h, hpo0 h⟩)
        (fun h => ⟨(hpqNz h).1, (hpqNz h).2.1, (hpqNz h).2.2, (hpoNz h).1, (hpoNz h).2⟩)
        hserNe hserBd (fun hn => by rw [hsome] at hn; cases hn)
        (fun ab2 hs2 => by rw [hsome] at hs2; cases hs2; exact ⟨(haSome ab_ hsome).2.1,
          (haSome ab_ hsome).2.2.1, (haSome ab_ hsome).2.2.2.1, rfl⟩)
        hpa3' hsa3')
  constructor
  · intro hpq_ne
    dsimp only [preP]; unfold_ctx
    ir_blk protoSignalMsgNew_ir_46
    ir_call rustNoAllocShimSpec
    ir_steps
    have hpq_toNat : (BitVec.ofNat 64 c.pqMsg.length).toNat = c.pqMsg.length := by
      have := c.hpq63; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    ir_call (rdlAllocSpec c.m.Heap c.m.Block pa2 sa2 c.m.mallocStackNeed) with pqOut
    swap; · exact ⟨by rw [hpq_toNat]; omega, by rw [hpq_toNat]; exact c.hpqMax,
      by decide, by rw [hpq_toNat]; change 1 ≤ c.pqMsg.length; omega,
      by rw [hpq_toNat]; exact hpa_pq, by rw [hpq_toNat]; exact hsa_pq⟩
    simp only [hpq_toNat]
    ir_pure_left ⟨hpqOutNe, _, _, hpqOutBd⟩
    ir_steps; ir_branch hoom
    · exfalso; simp [hpqOutNe] at hoom
    ir_blk protoSignalMsgNew_ir_47
    ir_sep_rw [show ptsToUninit pqOut c.pqMsg.length =
      ptsToUninit pqOut (BitVec.ofNat 64 c.pqMsg.length).toNat by rw [hpq_toNat]]
    ir_call (memcpyUninitSpec c.dqPq c.pqMsg) with _mc
    ir_pure_left _
    ir_steps
    rcases Option.eq_none_or_eq_some c.serializedAddrs with ha | ⟨ab_, ha⟩
    · rw [ha0 ha]
      ir_branch ha_br
      swap; · exfalso; revert ha_br; decide
      ir_alloca_reclaim (c.ab 0 + 56#64), 8
      ir_alloca_reclaim (c.ab 0 + 72#64), 216
      exact IRReaches.conseq (by unfold_ctx; simp only [SmNewMutCtx.pqOwn, hpq_ne, ↓reduceIte]; sep_cancel)
        (hb64_none pqOut _ (pa2 - mallocPhysCost c.pqMsg.length)
          (sa2 - mallocSlotsCost c.pqMsg.length) ha
          (fun h => absurd h hpq_ne) (fun _ => ⟨hpqOutNe, hpqOutBd⟩) hpa3 hsa3)
    · rw [(haSome ab_ ha).1]
      ir_branch ha_br
      · exfalso; revert ha_br; decide
      rw [← (haSome ab_ ha).1]
      ir_alloca_reclaim (c.ab 0 + 56#64), 8
      exact IRReaches.conseq (by unfold_ctx; simp only [SmNewMutCtx.pqOwn, hpq_ne, ↓reduceIte]; sep_cancel)
        (hb48_some pqOut (pa2 - mallocPhysCost c.pqMsg.length)
          (sa2 - mallocSlotsCost c.pqMsg.length) ab_ ha
          (fun h => absurd h hpq_ne) (fun _ => ⟨hpqOutNe, hpqOutBd⟩) hpa3 hsa3)
  · intro hpq_0
    dsimp only [preP]
    ir_blk protoSignalMsgNew_ir_63
    rcases Option.eq_none_or_eq_some c.serializedAddrs with ha | ⟨ab_, ha⟩
    · rw [ha0 ha]
      ir_branch ha_br
      · exfalso; revert ha_br; decide
      ir_alloca_reclaim (c.ab 0 + 56#64), 8
      ir_alloca_reclaim (c.ab 0 + 72#64), 216
      exact IRReaches.conseq (by simp only [SmNewMutCtx.pqOwn, hpq_0, ↓reduceIte]; sep_cancel)
        (hb64_none 1#64 _ pa2 sa2 ha (fun _ => rfl) (fun h => absurd hpq_0 h) (by omega) (by omega))
    · rw [(haSome ab_ ha).1]
      ir_branch ha_br
      swap; · exfalso; revert ha_br; decide
      rw [← (haSome ab_ ha).1]
      ir_alloca_reclaim (c.ab 0 + 56#64), 8
      exact IRReaches.conseq (by simp only [SmNewMutCtx.pqOwn, hpq_0, ↓reduceIte]; sep_cancel)
        (hb48_some 1#64 pa2 sa2 ab_ ha (fun _ => rfl) (fun h => absurd hpq_0 h) (by omega) (by omega))

-- Stage 3a: B39..B45/B62 — compute_mac, append 8B MAC, clone ctOutPtr -> B46/B63
private theorem smMut_b39_mac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl)
    (rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr addrCapWord addrLenWord pqCapWord : BitVec 64)
    (pa sa : Nat) (content : List (BitVec 8))
    (hcontent : content = serializeContent protoSignalCodec c.ver c.srk c.counter
      c.prevCounter c.ct c.pqMsg c.serializedAddrs)
    (hserLen63 : content.length + 8 < 2 ^ 63) (hcontent58 : content.length < 2 ^ 58)
    (hrkNe : rkPtr ≠ 0#64) (hrkBd : rkPtr.toNat + 33 ≤ 2 ^ 64)
    (hct0 : c.ct.length = 0 → ctTmpPtr = 1#64)
    (hctNz : c.ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + c.ct.length ≤ 2 ^ 64)
    (hpq0 : c.pqMsg.length = 0 → pqCapWord = vecNoneNicheWord)
    (hpqNz : c.pqMsg.length ≠ 0 → pqCapWord = BitVec.ofNat 64 c.pqMsg.length ∧
      pqTmpPtr ≠ 0#64 ∧ pqTmpPtr.toNat + c.pqMsg.length ≤ 2 ^ 64)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + (content.length + 8) ≤ 2 ^ 64)
    (ha0 : c.serializedAddrs = none → addrCapWord = vecNoneNicheWord)
    (haSome : ∀ ab_, c.serializedAddrs = some ab_ → addrCapWord = 36#64 ∧ addrBufPtr ≠ 0#64 ∧
      addrBufPtr.toNat + 36 ≤ 2 ^ 64 ∧ ab_.length = 36 ∧ addrLenWord = 36#64)
    (hpaMac : 2 * mallocPhysCost 33 + mallocPhysCost c.ct.length + mallocPhysCost c.pqMsg.length ≤ pa)
    (hsaMac : 2 * mallocSlotsCost 33 + mallocSlotsCost c.ct.length + mallocSlotsCost c.pqMsg.length ≤ sa)
    (hpaMin : c.physAvail - signalMessageNewPhysNeed c.ct.length c.pqMsg.length ≤
      computeMacPhysAfter pa - mallocPhysCost c.ct.length - mallocPhysCost c.pqMsg.length)
    (hsaMin : c.slotsAvail - smNewSlotsNeed ≤
      computeMacSlotsAfter sa - mallocSlotsCost c.ct.length - mallocSlotsCost c.pqMsg.length) :
    IRReaches protoSignalMsgNewIR (smNewMutCallees c.macFn c.m) c.ab c.postGoal 39
      [.i64 32#64, .i64 (BitVec.ofNat 64 content.length), .i64 c.sretPtr, .i64 rkPtr,
       .i64 pqTmpPtr, .i64 33#64, .i64 (BitVec.ofNat 64 c.ct.length),
       .i64 (BitVec.ofNat 64 c.pqMsg.length), .i64 addrCapWord, .i64 c.ctPtr]
      (ptsToU64 (c.ab 0) .full (c.counter.zeroExtend 64 ||| (c.prevCounter.zeroExtend 64 <<< 32)) ∗
        ptsToU64 (c.ab 0 + 8#64) .full c.srkPtr ∗ ptsToU64 (c.ab 0 + 16#64) .full c.localIkPtr ∗
        ptsToU64 (c.ab 0 + 24#64) .full c.remoteIkPtr ∗ ptsToU64 (c.ab 0 + 32#64) .full c.macKeyPtr ∗
        ptsToU64 (c.ab 0 + 40#64) .full ctTmpPtr ∗ ptsToUninit (c.ab 0 + 48#64) 4 ∗
        ptsToU32 (c.ab 0 + 52#64) .full (c.ver.zeroExtend 32) ∗
        ptsToU64 (c.ab 0 + 56#64) .full c.pqMsgPtr ∗ ptsToU64 (c.ab 0 + 64#64) .full pqCapWord ∗
        ptsToUninit (c.ab 0 + 72#64) 104 ∗ ptsToU64 (c.ab 0 + 176#64) .full addrBufPtr ∗
        ptsToU64 (c.ab 0 + 184#64) .full addrLenWord ∗ ptsToUninit (c.ab 0 + 192#64) 16 ∗
        VecU8CapOwn (c.ab 0 + 208#64) serPtr (content.length + 8) content ∗
        ptsToUninit (c.ab 0 + 232#64) 56 ∗ ptsToUninit c.sretPtr 120 ∗
        ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
        c.ctOwn ctTmpPtr ∗ c.pqOwn pqTmpPtr ∗ c.m.Block serPtr (content.length + 8) ∗
        c.addrBuf addrBufPtr ∗ c.roFrame ∗ c.m.Heap pa sa)
      (tailPost := c.tailGoal) := by
  have hab0_bd := c.hab0_bd; have hmacNw := c.hmacNw; have hctNw := c.hctNw
  unfold_ctx
  ir_sep_rw [show VecU8CapOwn (c.ab 0 + 208#64) serPtr (content.length + 8) content =
    (⌜(c.ab 0 + 208#64).toNat + 24 ≤ 2 ^ 64 ∧ content.length ≤ content.length + 8 ∧
      0 < content.length + 8 ∧ content.length + 8 < 2 ^ 63 ∧ serPtr ≠ 0#64 ∧
      serPtr.toNat + (content.length + 8) ≤ 2 ^ 64⌝ ∗
    ptsToU64 (c.ab 0 + 208#64) .full (BitVec.ofNat 64 (content.length + 8)) ∗
    ptsToU64 (c.ab 0 + 208#64 + 8#64) .full serPtr ∗
    ptsToU64 (c.ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 content.length) ∗
    ptsTo serPtr .full content ∗
    ptsToUninit (serPtr + BitVec.ofNat 64 content.length) (content.length + 8 - content.length)) from rfl]
  ir_pure_left _
  ir_alloca_split (c.ab 0 + 232#64), [48, 8]
  ir_blk protoSignalMsgNew_ir_39
  ir_call (computeMacSpecOf c.macFn (fun bs => 1 ≤ bs.length) c.m (c.ab 0 + 232#64)
    c.localIkPtr c.remoteIkPtr c.macKeyPtr serPtr c.dqLik c.dqRik c.dqMac .full
    c.localIk c.remoteIk c.macKey content pa sa) with _macRet
  swap; · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by bv_omega, hmacNw, by omega, hcontent58,
    by rw [hcontent]; simp [serializeContent], by omega, by omega⟩
  ir_sep_rw [smNew_ptsToU64_of_len8 (c.ab 0 + 232#64 + 8#64) _
    (c.hmacLen8 c.localIk c.remoteIk c.macKey content)]
  ir_steps
  ir_branch hmac_err
  · exfalso; revert hmac_err; decide
  ir_blk protoSignalMsgNew_ir_40
  ir_branch hge8_br
  · exfalso
    rw [smNew_bv64_sub_ofNat (content.length + 8) content.length hserLen63 (by omega),
      show content.length + 8 - content.length = 8 by omega] at hge8_br
    revert hge8_br; decide
  rw [show content.length + 8 - content.length = 8 by omega]
  ir_blk protoSignalMsgNew_ir_41
  have hser_app : (ptsTo serPtr .full content ∗
      ptsToU64 (serPtr + BitVec.ofNat 64 content.length) .full
        (word64OfBytesLE (c.macFn c.localIk c.remoteIk c.macKey content) 0)) =
      ptsTo serPtr .full (content ++ c.macFn c.localIk c.remoteIk c.macKey content) := by
    have hml := c.hmacLen8 c.localIk c.remoteIk c.macKey content
    rw [← smNew_ptsToU64_of_len8 _ _ hml, ptsTo_append (by omega)]
  rw [show BitVec.ofNat 64 content.length + 8#64 = BitVec.ofNat 64 (content.length + 8) by
    simp [BitVec.ofNat_add]]
  ir_branch hrealloc
  swap; · exfalso; simp at hrealloc
  ir_sep_rw [hser_app]
  ir_blk protoSignalMsgNew_ir_43
  let pa1 := computeMacPhysAfter pa
  let sa1 := computeMacSlotsAfter sa
  have hpa_ct : mallocPhysCost c.ct.length ≤ pa1 := by dsimp only [pa1, computeMacPhysAfter]; omega
  have hsa_ct : mallocSlotsCost c.ct.length ≤ sa1 := by dsimp only [sa1, computeMacSlotsAfter]; omega
  by_cases hc0 : c.ct.length = 0
  · ir_branch hct_br
    swap; · exfalso; simp [hc0] at hct_br
    ir_alloca_reclaim (c.ab 0 + 16#64), 24
    ir_alloca_reclaim (c.ab 0 + 192#64), 96
    ir_blk protoSignalMsgNew_ir_62
    have hpq := smMut_b46_pq_out c rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr addrCapWord
      addrLenWord pqCapWord 1#64 pa1 sa1 content hcontent hserLen63 hrkNe hrkBd hct0 hctNz
      (fun _ => rfl) (fun h => absurd hc0 h) hpq0 hpqNz hserNe hserBd ha0 haSome
      (by dsimp only [pa1, computeMacPhysAfter]; omega)
      (by dsimp only [sa1, computeMacSlotsAfter]; omega) (by omega) (by omega)
    by_cases hp0 : c.pqMsg.length = 0
    · ir_branch hpq_br
      · exfalso; simp [hp0] at hpq_br
      exact IRReaches.conseq (by unfold_ctx; simp only [SmNewMutCtx.ctOwn, hc0, ↓reduceIte]; sep_cancel) (hpq.2 hp0)
    · ir_branch hpq_br
      · exact IRReaches.conseq (by unfold_ctx; simp only [SmNewMutCtx.ctOwn, hc0, ↓reduceIte]; sep_cancel) (hpq.1 hp0)
      · exfalso
        have hnz := smNew_ofNat_ne_zero c.pqMsg.length c.hpq63 hp0
        simp only [bne, Bool.not_eq_false', hnz] at hpq_br; exact Bool.noConfusion hpq_br
  · ir_branch hct_br
    · exfalso; rw [smNew_ofNat_ne_zero c.ct.length c.hct63 hc0] at hct_br; cases hct_br
    ir_alloca_reclaim (c.ab 0 + 16#64), 24
    ir_alloca_reclaim (c.ab 0 + 192#64), 96
    ir_blk protoSignalMsgNew_ir_44
    ir_call rustNoAllocShimSpec
    ir_steps
    have hct_toNat : (BitVec.ofNat 64 c.ct.length).toNat = c.ct.length := by
      have := c.hct63; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    ir_call (rdlAllocSpec c.m.Heap c.m.Block pa1 sa1 c.m.mallocStackNeed) with ctOut
    swap; · exact ⟨by rw [hct_toNat]; omega, by rw [hct_toNat]; exact c.hctMax,
      by decide, by rw [hct_toNat]; change 1 ≤ c.ct.length; omega,
      by rw [hct_toNat]; exact hpa_ct, by rw [hct_toNat]; exact hsa_ct⟩
    simp only [hct_toNat]
    ir_pure_left ⟨hctOutNe, _, _, hctOutBd⟩
    ir_steps; ir_branch hoom_ct
    · exfalso; simp [hctOutNe] at hoom_ct
    ir_blk protoSignalMsgNew_ir_45
    ir_sep_rw [show ptsToUninit ctOut c.ct.length =
      ptsToUninit ctOut (BitVec.ofNat 64 c.ct.length).toNat by rw [hct_toNat]]
    ir_call (memcpyUninitSpec c.dqCt c.ct) with _mc
    ir_pure_left _
    ir_steps
    have hpq := smMut_b46_pq_out c rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr addrCapWord
      addrLenWord pqCapWord ctOut (pa1 - mallocPhysCost c.ct.length)
      (sa1 - mallocSlotsCost c.ct.length) content hcontent hserLen63 hrkNe hrkBd hct0 hctNz
      (fun h => absurd h hc0) (fun _ => ⟨hctOutNe, hctOutBd⟩) hpq0 hpqNz hserNe hserBd ha0 haSome
      (by dsimp only [pa1, computeMacPhysAfter]; omega)
      (by dsimp only [sa1, computeMacSlotsAfter]; omega) (by omega) (by omega)
    by_cases hp0 : c.pqMsg.length = 0
    · ir_branch hpq_br
      · exact IRReaches.conseq (by unfold_ctx; simp only [SmNewMutCtx.ctOwn, hc0, ↓reduceIte]; sep_cancel) (hpq.2 hp0)
      · exfalso; simp [hp0] at hpq_br
    · ir_branch hpq_br
      · exfalso; rw [smNew_ofNat_ne_zero c.pqMsg.length c.hpq63 hp0] at hpq_br; cases hpq_br
      exact IRReaches.conseq (by unfold_ctx; simp only [SmNewMutCtx.ctOwn, hc0, ↓reduceIte]; sep_cancel) (hpq.1 hp0)

-- Stage 2c: B35..B38 — Field 6 addresses (36B) when serializedAddrs = some ab_
private theorem smMut_b35_addr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl)
    (rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr aBuf aLen
      addrCapWord addrLenWord pqCapWord : BitVec 64)
    (pa sa cap : Nat) (bs5 bs6 ab_ : List (BitVec 8))
    (hsome : c.serializedAddrs = some ab_)
    (hbs6_def : bs6 = bs5 ++ encodeBytesField 6 c.serializedAddrs)
    (hbs6_eq : bs6 = serializeContent protoSignalCodec c.ver c.srk c.counter
      c.prevCounter c.ct c.pqMsg c.serializedAddrs)
    (hcapEq : cap = bs6.length + 8) (hcap63 : cap < 2 ^ 63) (hbs6_58 : bs6.length < 2 ^ 58)
    (hrkNe : rkPtr ≠ 0#64) (hrkBd : rkPtr.toNat + 33 ≤ 2 ^ 64)
    (hct0 : c.ct.length = 0 → ctTmpPtr = 1#64)
    (hctNz : c.ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + c.ct.length ≤ 2 ^ 64)
    (hpq0 : c.pqMsg.length = 0 → pqCapWord = vecNoneNicheWord)
    (hpqNz : c.pqMsg.length ≠ 0 → pqCapWord = BitVec.ofNat 64 c.pqMsg.length ∧
      pqTmpPtr ≠ 0#64 ∧ pqTmpPtr.toNat + c.pqMsg.length ≤ 2 ^ 64)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + cap ≤ 2 ^ 64)
    (haCap : addrCapWord = 36#64) (habNe : addrBufPtr ≠ 0#64)
    (habBd : addrBufPtr.toNat + 36 ≤ 2 ^ 64) (hab36 : ab_.length = 36)
    (haLen : addrLenWord = 36#64) (haBufEq : aBuf = addrBufPtr) (haLenEq : aLen = addrLenWord)
    (hpaMac : 2 * mallocPhysCost 33 + mallocPhysCost c.ct.length + mallocPhysCost c.pqMsg.length ≤
      pa - mallocPhysCost cap)
    (hsaMac : 2 * mallocSlotsCost 33 + mallocSlotsCost c.ct.length + mallocSlotsCost c.pqMsg.length ≤
      sa - mallocSlotsCost cap)
    (hpaMin : c.physAvail - signalMessageNewPhysNeed c.ct.length c.pqMsg.length ≤
      computeMacPhysAfter (pa - mallocPhysCost cap) - mallocPhysCost c.ct.length -
        mallocPhysCost c.pqMsg.length)
    (hsaMin : c.slotsAvail - smNewSlotsNeed ≤
      computeMacSlotsAfter (sa - mallocSlotsCost cap) - mallocSlotsCost c.ct.length -
        mallocSlotsCost c.pqMsg.length) :
    IRReaches protoSignalMsgNewIR (smNewMutCallees c.macFn c.m) c.ab c.postGoal 35
      [.i64 (BitVec.ofNat 64 bs5.length), .i64 32#64, .i64 c.sretPtr, .i64 rkPtr,
       .i64 pqTmpPtr, .i64 33#64, .i64 (BitVec.ofNat 64 c.ct.length),
       .i64 (BitVec.ofNat 64 c.pqMsg.length), .i64 addrCapWord, .i64 c.ctPtr]
      (ptsToU32 (c.ab 0) .full c.counter ∗ ptsToU32 (c.ab 0 + 4#64) .full c.prevCounter ∗
        ptsToU64 (c.ab 0 + 8#64) .full c.srkPtr ∗ ptsToU64 (c.ab 0 + 16#64) .full c.localIkPtr ∗
        ptsToU64 (c.ab 0 + 24#64) .full c.remoteIkPtr ∗ ptsToU64 (c.ab 0 + 32#64) .full c.macKeyPtr ∗
        ptsToU64 (c.ab 0 + 40#64) .full ctTmpPtr ∗ ptsToUninit (c.ab 0 + 48#64) 4 ∗
        ptsToU32 (c.ab 0 + 52#64) .full (c.ver.zeroExtend 32) ∗
        ptsToU64 (c.ab 0 + 56#64) .full c.pqMsgPtr ∗ ptsToU64 (c.ab 0 + 64#64) .full pqCapWord ∗
        ptsToUninit (c.ab 0 + 72#64) 104 ∗ ptsToU64 (c.ab 0 + 176#64) .full aBuf ∗
        ptsToU64 (c.ab 0 + 184#64) .full aLen ∗ ptsToUninit (c.ab 0 + 192#64) 16 ∗
        VecU8CapOwn (c.ab 0 + 208#64) serPtr cap bs5 ∗ ptsToUninit (c.ab 0 + 232#64) 56 ∗
        ptsToUninit c.sretPtr 120 ∗ ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
        c.ctOwn ctTmpPtr ∗ c.pqOwn pqTmpPtr ∗ c.m.Block serPtr cap ∗ c.addrBuf addrBufPtr ∗
        c.roFrame ∗ c.m.Heap (pa - mallocPhysCost cap) (sa - mallocSlotsCost cap))
      (tailPost := c.tailGoal) := by
  have hab0_bd := c.hab0_bd
  rw [haBufEq, haLenEq]
  have hbs5_lt : bs5.length < cap := by
    have : bs5.length ≤ bs6.length := by rw [hbs6_def, List.length_append]; omega
    omega
  ir_sep_apply (vecU8CapOwn_open_push1 (c.ab 0 + 208#64) serPtr cap bs5 (by omega))
  ir_pure_left _
  ir_blk protoSignalMsgNew_ir_35
  ir_branch hb35_br
  · exfalso; rw [smNew_sub_ne_zero cap bs5.length hcap63 hbs5_lt] at hb35_br; cases hb35_br
  ir_blk protoSignalMsgNew_ir_36
  rw [show BitVec.ofNat 64 bs5.length + 1#64 = BitVec.ofNat 64 (bs5.length + 1) by
    simp [BitVec.ofNat_add]]
  ir_sep_apply (vecU8CapOwn_close_push1 (c.ab 0 + 208#64) serPtr cap bs5 0x32#8
    (by bv_omega) (by omega) hcap63 hserNe hserBd)
  have hf6_eq : encodeBytesField 6 (some ab_) = [0x32#8] ++ encodeVarint 36#64 ++ ab_ := by
    rw [encodeBytesField_eq_spqr rfl, hab36]; rfl
  have hf6_len : (bs5 ++ [0x32#8]).length + (encodeVarint 36#64).length + 36 ≤ cap := by
    have h6 : bs6.length = bs5.length + (encodeBytesField 6 (some ab_)).length := by
      rw [hbs6_def, hsome, List.length_append]
    rw [hf6_eq] at h6; simp only [List.length_append, hab36] at h6 ⊢; omega
  rw [haLen]
  ir_call (prostEncodeVarintCapSpec 36#64 (c.ab 0 + 208#64) serPtr cap (bs5 ++ [0x32#8])) with _ev6
  swap; · exact ⟨rfl, rfl, by omega⟩
  set bs5a := (bs5 ++ [0x32#8]) ++ encodeVarint 36#64
  have hbs5a_le : bs5a.length + 36 ≤ cap := by
    dsimp only [bs5a]; simp only [List.length_append] at hf6_len ⊢; omega
  ir_sep_apply (vecU8CapOwn_open_copy (c.ab 0 + 208#64) serPtr cap 36 bs5a hbs5a_le)
  ir_pure_left _
  ir_steps
  ir_branch hb36_br
  · exfalso; rw [smNew_append_bytes_check cap bs5a.length 36 hcap63 hbs5a_le] at hb36_br; cases hb36_br
  ir_blk protoSignalMsgNew_ir_37
  ir_branch hb37_br
  · exfalso; revert hb37_br; decide
  ir_blk protoSignalMsgNew_ir_38
  ir_sep_rw [show c.addrBuf addrBufPtr = (ptsTo addrBufPtr .full ab_ ∗ c.m.Block addrBufPtr 36) by
    simp [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, hsome]]
  ir_call (memcpyUninitSpec .full ab_) with _mc6
  swap; · exact ⟨by rw [hab36]; rfl, smNew_bv64_add_bound serPtr bs5a.length 36 cap hserBd hbs5a_le, habBd⟩
  ir_pure_left _
  ir_steps
  rw [show BitVec.ofNat 64 bs5a.length + 36#64 = BitVec.ofNat 64 (bs5a.length + ab_.length) by
    rw [hab36]; simp [BitVec.ofNat_add]]
  ir_sep_rw [show ptsToUninit (serPtr + BitVec.ofNat 64 (bs5a.length + 36)) (cap - (bs5a.length + 36)) =
    ptsToUninit (serPtr + BitVec.ofNat 64 (bs5a.length + ab_.length)) (cap - (bs5a.length + ab_.length)) by
    rw [hab36]]
  ir_sep_apply (vecU8CapOwn_close_copy (c.ab 0 + 208#64) serPtr cap bs5a ab_
    (by bv_omega) (by rw [hab36]; exact hbs5a_le) (by omega) hcap63 hserNe hserBd)
  have hbs6_app : bs5a ++ ab_ = bs6 := by
    dsimp only [bs5a]; rw [hbs6_def, hsome, hf6_eq]; simp [List.append_assoc]
  rw [hbs6_app, show bs5a.length + ab_.length = bs6.length by rw [← List.length_append, hbs6_app], hcapEq]
  ir_sep_rw [← smNew_u32_pair_of_pack (c.ab 0) c.counter c.prevCounter]
  exact IRReaches.conseq
    (by rw [haLen, hcapEq]; simp only [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, hsome]; sep_cancel)
    (smMut_b39_mac c rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr addrCapWord addrLenWord pqCapWord
      (pa - mallocPhysCost cap) (sa - mallocSlotsCost cap) bs6 hbs6_eq
      (by omega) hbs6_58 hrkNe hrkBd hct0 hctNz hpq0 hpqNz hserNe (by omega)
      (fun hn => by rw [hsome] at hn; cases hn)
      (fun ab2 hs2 => by rw [hsome] at hs2; cases hs2; exact ⟨haCap, habNe, habBd, hab36, haLen⟩)
      hpaMac hsaMac hpaMin hsaMin)

-- Stage 2b: B27..B34 — Field 5 pqRatchet + Field 6 dispatch
private theorem smMut_b27_rest {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl)
    (rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr aBuf aLen
      addrCapWord addrLenWord pqCapWord : BitVec 64)
    (pa sa cap : Nat) (bs4 bs5 bs6 : List (BitVec 8))
    (hbs5_def : bs5 = bs4 ++ encodeBytesField 5 (if c.pqMsg.isEmpty then none else some c.pqMsg))
    (hbs6_def : bs6 = bs5 ++ encodeBytesField 6 c.serializedAddrs)
    (hbs6_eq : bs6 = serializeContent protoSignalCodec c.ver c.srk c.counter
      c.prevCounter c.ct c.pqMsg c.serializedAddrs)
    (hcapEq : cap = bs6.length + 8) (hcap63 : cap < 2 ^ 63) (hbs6_58 : bs6.length < 2 ^ 58)
    (hrkNe : rkPtr ≠ 0#64) (hrkBd : rkPtr.toNat + 33 ≤ 2 ^ 64)
    (hct0 : c.ct.length = 0 → ctTmpPtr = 1#64)
    (hctNz : c.ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + c.ct.length ≤ 2 ^ 64)
    (hpq0 : c.pqMsg.length = 0 → pqCapWord = vecNoneNicheWord)
    (hpqNz : c.pqMsg.length ≠ 0 → pqCapWord = BitVec.ofNat 64 c.pqMsg.length ∧
      pqTmpPtr ≠ 0#64 ∧ pqTmpPtr.toNat + c.pqMsg.length ≤ 2 ^ 64)
    (hserNe : serPtr ≠ 0#64) (hserBd : serPtr.toNat + cap ≤ 2 ^ 64)
    (ha0 : c.serializedAddrs = none → addrCapWord = vecNoneNicheWord)
    (haSome : ∀ ab_, c.serializedAddrs = some ab_ → addrCapWord = 36#64 ∧ addrBufPtr ≠ 0#64 ∧
      addrBufPtr.toNat + 36 ≤ 2 ^ 64 ∧ ab_.length = 36 ∧ addrLenWord = 36#64)
    (haBufEq : ∀ ab_, c.serializedAddrs = some ab_ → aBuf = addrBufPtr ∧ aLen = addrLenWord)
    (hpaMac : 2 * mallocPhysCost 33 + mallocPhysCost c.ct.length + mallocPhysCost c.pqMsg.length ≤
      pa - mallocPhysCost cap)
    (hsaMac : 2 * mallocSlotsCost 33 + mallocSlotsCost c.ct.length + mallocSlotsCost c.pqMsg.length ≤
      sa - mallocSlotsCost cap)
    (hpaMin : c.physAvail - signalMessageNewPhysNeed c.ct.length c.pqMsg.length ≤
      computeMacPhysAfter (pa - mallocPhysCost cap) - mallocPhysCost c.ct.length -
        mallocPhysCost c.pqMsg.length)
    (hsaMin : c.slotsAvail - smNewSlotsNeed ≤
      computeMacSlotsAfter (sa - mallocSlotsCost cap) - mallocSlotsCost c.ct.length -
        mallocSlotsCost c.pqMsg.length) :
    IRReaches protoSignalMsgNewIR (smNewMutCallees c.macFn c.m) c.ab c.postGoal 27
      [.i64 pqCapWord, .i64 rkPtr, .i64 ctTmpPtr, .i64 (BitVec.ofNat 64 bs4.length),
       .i64 (BitVec.ofNat 64 c.pqMsg.length), .i64 c.sretPtr, .i64 pqTmpPtr,
       .i64 33#64, .i64 (BitVec.ofNat 64 c.ct.length), .i64 c.ctPtr]
      (ptsToU32 (c.ab 0) .full c.counter ∗ ptsToU32 (c.ab 0 + 4#64) .full c.prevCounter ∗
        ptsToU64 (c.ab 0 + 8#64) .full c.srkPtr ∗ ptsToU64 (c.ab 0 + 16#64) .full c.localIkPtr ∗
        ptsToU64 (c.ab 0 + 24#64) .full c.remoteIkPtr ∗ ptsToU64 (c.ab 0 + 32#64) .full c.macKeyPtr ∗
        ptsToU64 (c.ab 0 + 40#64) .full 32#64 ∗ ptsToUninit (c.ab 0 + 48#64) 4 ∗
        ptsToU32 (c.ab 0 + 52#64) .full (c.ver.zeroExtend 32) ∗
        ptsToU64 (c.ab 0 + 56#64) .full c.pqMsgPtr ∗ ptsToU64 (c.ab 0 + 64#64) .full pqCapWord ∗
        ptsToUninit (c.ab 0 + 72#64) 96 ∗ ptsToU64 (c.ab 0 + 168#64) .full addrCapWord ∗
        ptsToU64 (c.ab 0 + 176#64) .full aBuf ∗ ptsToU64 (c.ab 0 + 184#64) .full aLen ∗
        ptsToUninit (c.ab 0 + 192#64) 16 ∗ VecU8CapOwn (c.ab 0 + 208#64) serPtr cap bs4 ∗
        ptsToUninit (c.ab 0 + 232#64) 56 ∗ ptsToUninit c.sretPtr 120 ∗
        ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
        c.ctOwn ctTmpPtr ∗ c.pqOwn pqTmpPtr ∗ c.m.Block serPtr cap ∗ c.addrBuf addrBufPtr ∗
        c.roFrame ∗ c.m.Heap (pa - mallocPhysCost cap) (sa - mallocSlotsCost cap))
      (tailPost := c.tailGoal) := by
  have hab0_bd := c.hab0_bd
  ir_blk protoSignalMsgNew_ir_27
  by_cases hp0 : c.pqMsg.length = 0
  · have hpq_emp : c.pqMsg = [] := List.eq_nil_of_length_eq_zero hp0
    have hbs5_eq4 : bs5 = bs4 := by rw [hbs5_def]; simp [hpq_emp, encodeBytesField]
    rw [hpq0 hp0]
    ir_branch hb27_br
    swap; · exfalso; revert hb27_br; decide
    ir_blk protoSignalMsgNew_ir_34
    rcases Option.eq_none_or_eq_some c.serializedAddrs with ha | ⟨ab_, ha⟩
    · have hbs6_eq4 : bs6 = bs4 := by rw [hbs6_def, ha, hbs5_eq4]; simp [encodeBytesField]
      rw [ha0 ha]
      ir_branch hb34_br
      swap; · exfalso; revert hb34_br; decide
      ir_alloca_reclaim (c.ab 0 + 72#64), 104
      rw [← hbs6_eq4, hcapEq]
      ir_sep_rw [← smNew_u32_pair_of_pack (c.ab 0) c.counter c.prevCounter]
      exact IRReaches.conseq
        (by rw [hcapEq]; simp only [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, ha]; sep_cancel)
        (smMut_b39_mac c rkPtr ctTmpPtr pqTmpPtr serPtr aBuf vecNoneNicheWord aLen vecNoneNicheWord
          (pa - mallocPhysCost cap) (sa - mallocSlotsCost cap) bs6 hbs6_eq
          (by omega) hbs6_58 hrkNe hrkBd hct0 hctNz (fun _ => rfl) (fun h => absurd hp0 h)
          hserNe (by omega) (fun _ => rfl) (fun _ hs2 => by rw [ha] at hs2; cases hs2)
          hpaMac hsaMac hpaMin hsaMin)
    · obtain ⟨hac, habNe, habBd, hab36, hal⟩ := haSome ab_ ha
      obtain ⟨haBuf, haLen⟩ := haBufEq ab_ ha
      rw [hac]
      ir_branch hb34_br
      · exfalso; revert hb34_br; decide
      ir_alloca_reclaim (c.ab 0 + 72#64), 104
      rw [← hac, ← hpq0 hp0, ← hbs5_eq4]
      exact IRReaches.conseq (by sep_cancel)
        (smMut_b35_addr c rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr aBuf aLen addrCapWord
          addrLenWord pqCapWord pa sa cap bs5 bs6 ab_ ha hbs6_def hbs6_eq hcapEq hcap63 hbs6_58
          hrkNe hrkBd hct0 hctNz hpq0 hpqNz hserNe hserBd hac habNe habBd hab36 hal haBuf haLen
          hpaMac hsaMac hpaMin hsaMin)
  · obtain ⟨hpqCapEq, hpqNe, hpqBd⟩ := hpqNz hp0
    have hpq_ne_emp : c.pqMsg.isEmpty = false := by cases h : c.pqMsg <;> simp [h] at hp0 ⊢
    rw [hpqCapEq]
    ir_branch hb27_br
    · exfalso; rw [smNew_add_one_z_false c.pqMsg.length c.hpq63] at hb27_br; cases hb27_br
    have hbs4_lt : bs4.length < cap := by
      have : bs4.length ≤ bs6.length := by rw [hbs6_def, hbs5_def, List.length_append, List.length_append]; omega
      omega
    ir_sep_apply (vecU8CapOwn_open_push1 (c.ab 0 + 208#64) serPtr cap bs4 (by omega))
    ir_pure_left _
    ir_blk protoSignalMsgNew_ir_28
    ir_branch hb28_br
    · exfalso; rw [smNew_sub_ne_zero cap bs4.length hcap63 hbs4_lt] at hb28_br; cases hb28_br
    ir_blk protoSignalMsgNew_ir_29
    rw [show BitVec.ofNat 64 bs4.length + 1#64 = BitVec.ofNat 64 (bs4.length + 1) by
      simp [BitVec.ofNat_add]]
    ir_sep_apply (vecU8CapOwn_close_push1 (c.ab 0 + 208#64) serPtr cap bs4 0x2a#8
      (by bv_omega) (by omega) hcap63 hserNe hserBd)
    have hf5_eq : encodeBytesField 5 (some c.pqMsg) =
        [0x2a#8] ++ encodeVarint (BitVec.ofNat 64 c.pqMsg.length) ++ c.pqMsg := by
      rw [encodeBytesField_eq_spqr rfl]; rfl
    have hf5_len : (bs4 ++ [0x2a#8]).length +
        (encodeVarint (BitVec.ofNat 64 c.pqMsg.length)).length + c.pqMsg.length ≤ cap := by
      have h5 : bs5.length ≤ bs6.length := by rw [hbs6_def, List.length_append]; omega
      rw [hbs5_def, hpq_ne_emp] at h5; simp only [Bool.false_eq_true, ↓reduceIte] at h5
      rw [hf5_eq] at h5; simp only [List.length_append] at h5 ⊢; omega
    ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 c.pqMsg.length)
      (c.ab 0 + 208#64) serPtr cap (bs4 ++ [0x2a#8])) with _ev5
    swap; · exact ⟨rfl, rfl, by omega⟩
    set bs4a := (bs4 ++ [0x2a#8]) ++ encodeVarint (BitVec.ofNat 64 c.pqMsg.length)
    have hbs4a_le : bs4a.length + c.pqMsg.length ≤ cap := by
      dsimp only [bs4a]; simp only [List.length_append] at hf5_len ⊢; omega
    ir_sep_apply (vecU8CapOwn_open_copy (c.ab 0 + 208#64) serPtr cap c.pqMsg.length bs4a hbs4a_le)
    ir_pure_left _
    ir_steps
    ir_branch hb29_br
    · exfalso; rw [smNew_append_bytes_check cap bs4a.length c.pqMsg.length hcap63 hbs4a_le] at hb29_br; cases hb29_br
    ir_blk protoSignalMsgNew_ir_30
    ir_branch hb30_br
    · exfalso; rw [smNew_ofNat_ne_zero c.pqMsg.length c.hpq63 hp0] at hb30_br; cases hb30_br
    ir_blk protoSignalMsgNew_ir_31
    ir_sep_rw [show c.pqOwn pqTmpPtr = (ptsTo pqTmpPtr .full c.pqMsg ∗ c.m.Block pqTmpPtr c.pqMsg.length) by
      simp [SmNewMutCtx.pqOwn, hp0]]
    have hpq_toNat : (BitVec.ofNat 64 c.pqMsg.length).toNat = c.pqMsg.length := by
      have := c.hpq63; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    ir_sep_rw [show ptsToUninit (serPtr + BitVec.ofNat 64 bs4a.length) c.pqMsg.length =
      ptsToUninit (serPtr + BitVec.ofNat 64 bs4a.length) (BitVec.ofNat 64 c.pqMsg.length).toNat by
      rw [hpq_toNat]]
    ir_call (memcpyUninitSpec .full c.pqMsg) with _mc5
    swap; · exact ⟨by rw [hpq_toNat],
      by rw [hpq_toNat]; exact smNew_bv64_add_bound serPtr bs4a.length c.pqMsg.length cap hserBd hbs4a_le,
      by rw [hpq_toNat]; exact hpqBd⟩
    ir_pure_left _
    ir_steps
    rw [show BitVec.ofNat 64 bs4a.length + BitVec.ofNat 64 c.pqMsg.length =
      BitVec.ofNat 64 (bs4a.length + c.pqMsg.length) by simp [BitVec.ofNat_add]]
    ir_sep_apply (vecU8CapOwn_close_copy (c.ab 0 + 208#64) serPtr cap bs4a c.pqMsg
      (by bv_omega) hbs4a_le (by omega) hcap63 hserNe hserBd)
    have hbs5_app : bs4a ++ c.pqMsg = bs5 := by
      dsimp only [bs4a]; rw [hbs5_def, hpq_ne_emp]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hf5_eq]; simp [List.append_assoc]
    rw [hbs5_app, show bs4a.length + c.pqMsg.length = bs5.length by rw [← List.length_append, hbs5_app]]
    ir_blk protoSignalMsgNew_ir_32
    rcases Option.eq_none_or_eq_some c.serializedAddrs with ha | ⟨ab_, ha⟩
    · have hbs6_eq5 : bs6 = bs5 := by rw [hbs6_def, ha]; simp [encodeBytesField]
      rw [ha0 ha]
      ir_branch hb32_br
      · exfalso; revert hb32_br; decide
      ir_alloca_reclaim (c.ab 0 + 72#64), 104
      ir_blk protoSignalMsgNew_ir_33
      rw [← hbs6_eq5, hcapEq]
      ir_sep_rw [← smNew_u32_pair_of_pack (c.ab 0) c.counter c.prevCounter]
      exact IRReaches.conseq
        (by rw [hcapEq]; simp only [SmNewMutCtx.pqOwn, SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, hp0, ha, ↓reduceIte]; sep_cancel)
        (smMut_b39_mac c rkPtr ctTmpPtr pqTmpPtr serPtr aBuf vecNoneNicheWord aLen
          (BitVec.ofNat 64 c.pqMsg.length) (pa - mallocPhysCost cap) (sa - mallocSlotsCost cap)
          bs6 hbs6_eq (by omega) hbs6_58 hrkNe hrkBd hct0 hctNz
          (fun h => absurd h hp0) (fun _ => ⟨rfl, hpqNe, hpqBd⟩) hserNe (by omega)
          (fun _ => rfl) (fun _ hs2 => by rw [ha] at hs2; cases hs2)
          hpaMac hsaMac hpaMin hsaMin)
    · obtain ⟨hac, habNe, habBd, hab36, hal⟩ := haSome ab_ ha
      obtain ⟨haBuf, haLen⟩ := haBufEq ab_ ha
      rw [hac]
      ir_branch hb32_br
      swap; · exfalso; revert hb32_br; decide
      ir_alloca_reclaim (c.ab 0 + 72#64), 104
      rw [← hac]
      ir_sep_rw [show ptsToU64 (c.ab 0 + 64#64) .full (BitVec.ofNat 64 c.pqMsg.length) =
        ptsToU64 (c.ab 0 + 64#64) .full pqCapWord by rw [hpqCapEq]]
      exact IRReaches.conseq (by simp only [SmNewMutCtx.pqOwn, hp0, ↓reduceIte]; sep_cancel)
        (smMut_b35_addr c rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr aBuf aLen addrCapWord
          addrLenWord pqCapWord pa sa cap bs5 bs6 ab_ ha hbs6_def hbs6_eq hcapEq hcap63 hbs6_58
          hrkNe hrkBd hct0 hctNz hpq0 hpqNz hserNe hserBd hac habNe habBd hab36 hal haBuf haLen
          hpaMac hsaMac hpaMin hsaMin)

-- Stage 2a: B9..B26 — wire encoded_len, alloc serPtr, encode fields 1..4 -> B27
private theorem smMut_b9_wire {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl)
    (rkPtr ctTmpPtr pqTmpPtr addrBufPtr pqCapWord addrCapWord addrLenWord : BitVec 64)
    (addrSome : Bool) (pa sa : Nat)
    (ha0 : c.serializedAddrs = none → addrSome = false ∧ addrCapWord = vecNoneNicheWord)
    (haSome : ∀ ab_, c.serializedAddrs = some ab_ → addrSome = true ∧ addrCapWord = 36#64 ∧
      addrBufPtr ≠ 0#64 ∧ addrBufPtr.toNat + 36 ≤ 2 ^ 64 ∧ ab_.length = 36 ∧ addrLenWord = 36#64)
    (hrkNe : rkPtr ≠ 0#64) (hrkBd : rkPtr.toNat + 33 ≤ 2 ^ 64)
    (hct0 : c.ct.length = 0 → ctTmpPtr = 1#64)
    (hctNz : c.ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + c.ct.length ≤ 2 ^ 64)
    (hpq0 : c.pqMsg.length = 0 → pqCapWord = vecNoneNicheWord)
    (hpqNz : c.pqMsg.length ≠ 0 → pqCapWord = BitVec.ofNat 64 c.pqMsg.length ∧
      pqTmpPtr ≠ 0#64 ∧ pqTmpPtr.toNat + c.pqMsg.length ≤ 2 ^ 64)
    (hpaEq : pa = smNewPaD c.ct.length c.pqMsg.length c.physAvail (addrPhysOf addrSome))
    (hsaEq : sa = smNewSaD c.ct.length c.pqMsg.length c.slotsAvail (addrSlotsOf addrSome)) :
    IRReaches protoSignalMsgNewIR (smNewMutCallees c.macFn c.m) c.ab c.postGoal 9
      [.i64 (c.counter.zeroExtend 64), .i64 (c.prevCounter.zeroExtend 64), .i64 c.srkPtr,
       .i64 33#64, .i64 rkPtr, .i64 (BitVec.ofNat 64 c.ct.length), .i64 ctTmpPtr,
       .i64 pqCapWord, .i64 pqTmpPtr, .i64 (BitVec.ofNat 64 c.pqMsg.length),
       .i64 c.sretPtr, .i64 c.ctPtr]
      (c.preStack0 ∗ c.preAddrSlots addrCapWord addrBufPtr addrLenWord ∗
        ptsToUninit c.sretPtr 120 ∗ ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
        c.ctOwn ctTmpPtr ∗ c.pqOwn pqTmpPtr ∗ c.addrBuf addrBufPtr ∗ c.roFrame ∗ c.m.Heap pa sa)
      (tailPost := c.tailGoal) := by
  have hab0_bd := c.hab0_bd; have hctMax := c.hctMax; have hpqMax := c.hpqMax
  have hmax63 := c.hmax63; have hlenMax := c.hlenMax
  unfold_ctx
  let hdr : ProtoWireSignalMessageHdr :=
    { ratchetKey := some ⟨33, rkPtr, 33⟩
      ciphertext := some ⟨c.ct.length, ctTmpPtr, c.ct.length⟩
      pqRatchet := if c.pqMsg.isEmpty then none else some ⟨c.pqMsg.length, pqTmpPtr, c.pqMsg.length⟩
      addresses := c.serializedAddrs.map fun _ => ⟨36, addrBufPtr, 36⟩
      counter := some c.counter, previousCounter := some c.prevCounter }
  have hwire_le : protoWireSignalMessageEncodedLen hdr ≤ c.ct.length + c.pqMsg.length + 135 :=
    smNew_wireLen_le hdr c.ct.length c.pqMsg.length rfl rfl
      (by dsimp only [hdr]; cases c.pqMsg <;> rfl)
      (fun s hs => by
        dsimp only [hdr] at hs; cases ha : c.serializedAddrs with
        | none => simp [ha] at hs | some _ => simp [ha] at hs; subst hs; simp)
  set wireLen := protoWireSignalMessageEncodedLen hdr
  set cap := wireLen + 9
  have hcap63 := smNew_cap_le_63 c.ct.length c.pqMsg.length cap hctMax hpqMax (by omega)
  have hbud := smNew_budgets_ok c.ct.length c.pqMsg.length cap c.physAvail c.slotsAvail
    (addrPhysOf addrSome) (addrSlotsOf addrSome) (addrPhysOf_le addrSome)
    (addrSlotsOf_le addrSome) (by omega) c.hphys c.hslots
  have hcontent_len : (serializeContent protoSignalCodec c.ver c.srk c.counter c.prevCounter
      c.ct c.pqMsg c.serializedAddrs).length = 1 + wireLen :=
    smNew_content_len_eq c.ver c.srk c.counter c.prevCounter c.ct c.pqMsg c.serializedAddrs 36
      rkPtr ctTmpPtr pqTmpPtr addrBufPtr (fun ab_ hs => (haSome ab_ hs).2.2.2.2.1)
  ir_alloca_split (c.ab 0), [8, 8]
  ir_alloca_split (c.ab 0 + 96#64), [16, 16, 16, 16, 8, 16, 8, 8, 8, 80]
  ir_sep_rw [show (ptsToU64 (c.ab 0 + 72#64) .full addrCapWord ∗
      ptsToU64 (c.ab 0 + 80#64) .full addrBufPtr) =
    ptsToU128 (c.ab 0 + 72#64) .full
      (addrCapWord.zeroExtend 128 ||| (addrBufPtr.zeroExtend 128 <<< 64)) by
    rw [← smNew_u64_pair_eq_u128, BitVec.add_assoc]; rfl]
  ir_blk protoSignalMsgNew_ir_9
  ir_sep_rw [show ptsToU128 (c.ab 0 + 168#64) .full
      (addrCapWord.zeroExtend 128 ||| (addrBufPtr.zeroExtend 128 <<< 64)) =
    (ptsToU64 (c.ab 0 + 168#64) .full addrCapWord ∗
      ptsToU64 (c.ab 0 + 176#64) .full addrBufPtr) by
    rw [← smNew_u64_pair_eq_u128, BitVec.add_assoc]; rfl]
  have htr_c : BitVec.truncate 32 (c.counter.zeroExtend 64) = c.counter := by bv_omega
  have htr_pc : BitVec.truncate 32 (c.prevCounter.zeroExtend 64) = c.prevCounter := by bv_omega
  rw [htr_c, htr_pc]
  have hhdr_at :
      (ptsToU64 (c.ab 0 + 96#64) .full 33#64 ∗ ptsToU64 (c.ab 0 + 104#64) .full rkPtr ∗
       ptsToU64 (c.ab 0 + 112#64) .full 33#64 ∗
       ptsToU64 (c.ab 0 + 120#64) .full (BitVec.ofNat 64 c.ct.length) ∗
       ptsToU64 (c.ab 0 + 128#64) .full ctTmpPtr ∗
       ptsToU64 (c.ab 0 + 136#64) .full (BitVec.ofNat 64 c.ct.length) ∗
       ptsToU64 (c.ab 0 + 144#64) .full pqCapWord ∗ ptsToU64 (c.ab 0 + 152#64) .full pqTmpPtr ∗
       ptsToU64 (c.ab 0 + 160#64) .full (BitVec.ofNat 64 c.pqMsg.length) ∗
       ptsToU64 (c.ab 0 + 168#64) .full addrCapWord ∗ ptsToU64 (c.ab 0 + 176#64) .full addrBufPtr ∗
       ptsToU64 (c.ab 0 + 184#64) .full addrLenWord ∗
       ptsToU64 (c.ab 0 + 192#64) .full (1#64 ||| (c.counter.zeroExtend 64 <<< 32)) ∗
       ptsToU64 (c.ab 0 + 200#64) .full (1#64 ||| (c.prevCounter.zeroExtend 64 <<< 32))) ⊢
      ProtoWireSignalMessageAt (c.ab 0 + 96#64) .full hdr := by
    unfold ProtoWireSignalMessageAt
    refine pure_sepConj_intro_left (by bv_omega) ?_
    have h1 := smNew_pack_optSlot_some (c.ab 0 + 96#64) rkPtr 33 (by bv_omega) (by decide)
    have h2 := smNew_pack_optSlot_some (c.ab 0 + 96#64 + 0x18#64) ctTmpPtr c.ct.length
      (by bv_omega) c.hct63
    have h3 : (ptsToU64 (c.ab 0 + 144#64) .full pqCapWord ∗ ptsToU64 (c.ab 0 + 152#64) .full pqTmpPtr ∗
        ptsToU64 (c.ab 0 + 160#64) .full (BitVec.ofNat 64 c.pqMsg.length)) ⊢
        OptWireVecSlotAt (c.ab 0 + 96#64 + 0x30#64) .full hdr.pqRatchet := by
      dsimp only [hdr]; rw [show c.ab 0 + 96#64 + 0x30#64 = c.ab 0 + 144#64 by bv_omega]
      cases hp : c.pqMsg with
      | nil =>
        dsimp only [List.isEmpty]; rw [hpq0 (by simp [hp])]
        simpa [BitVec.add_assoc, BitVec.reduceAdd] using
          smNew_pack_optSlot_none_words (c.ab 0 + 144#64) pqTmpPtr
            (BitVec.ofNat 64 ([] : List (BitVec 8)).length) (by bv_omega)
      | cons a tl =>
        dsimp only [List.isEmpty]; rw [(hpqNz (by simp [hp])).1, hp]
        simpa [BitVec.add_assoc, BitVec.reduceAdd] using
          smNew_pack_optSlot_some (c.ab 0 + 144#64) pqTmpPtr (a :: tl).length
            (by bv_omega) (by rw [hp] at hpqMax; omega)
    have h4 : (ptsToU64 (c.ab 0 + 168#64) .full addrCapWord ∗ ptsToU64 (c.ab 0 + 176#64) .full addrBufPtr ∗
        ptsToU64 (c.ab 0 + 184#64) .full addrLenWord) ⊢
        OptWireVecSlotAt (c.ab 0 + 96#64 + 0x48#64) .full hdr.addresses := by
      dsimp only [hdr]; rw [show c.ab 0 + 96#64 + 0x48#64 = c.ab 0 + 168#64 by bv_omega]
      cases ha : c.serializedAddrs with
      | none =>
        dsimp only [Option.map]; rw [(ha0 ha).2]
        simpa [BitVec.add_assoc, BitVec.reduceAdd] using
          smNew_pack_optSlot_none_words (c.ab 0 + 168#64) addrBufPtr addrLenWord (by bv_omega)
      | some ab_ =>
        dsimp only [Option.map]; obtain ⟨_, hac, _, _, _, hal⟩ := haSome ab_ ha
        rw [hac, hal]
        simpa [BitVec.add_assoc, BitVec.reduceAdd] using
          smNew_pack_optSlot_some (c.ab 0 + 168#64) addrBufPtr 36 (by bv_omega) (by decide)
    have h5 := smNew_pack_optU32 (c.ab 0 + 96#64 + 0x60#64) c.counter (by bv_omega)
    have h6 := smNew_pack_optU32 (c.ab 0 + 96#64 + 0x68#64) c.prevCounter (by bv_omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, hdr] at h1 h2 h3 h4 h5 h6 ⊢
    sep_rw [h1, h2, h3, h4, h5, h6]; sep_perm
  ir_sep_apply hhdr_at
  ir_call (wireSignalMessageEncodedLenSpec (c.ab 0 + 96#64) .full hdr) with wlenRet
  swap; · exact ⟨rfl, by omega⟩
  ir_pure_left hwlen; subst wlenRet
  have hwl63 : wireLen < 2 ^ 63 := by omega
  ir_steps
  ir_branch hov1
  · exfalso; rw [smNew_addPState_c_false wireLen hwl63] at hov1; cases hov1
  ir_blk protoSignalMsgNew_ir_10
  ir_branch hov2
  · exfalso; rw [smNew_subPState_add9_c_true wireLen (by omega)] at hov2; cases hov2
  ir_blk protoSignalMsgNew_ir_11
  rw [show BitVec.ofNat 64 wireLen + 9#64 = BitVec.ofNat 64 cap by simp [cap, BitVec.ofNat_add]]
  ir_branch hbit
  swap; · exfalso; rw [smNew_ofNat64_getLsbD63_false hcap63.1] at hbit; simp at hbit
  -- B14: store (counter, prevCounter) at ab 0, alloc serPtr of size cap
  ir_blk protoSignalMsgNew_ir_14
  rw [htr_c, htr_pc]
  ir_call rustNoAllocShimSpec
  ir_steps
  have hcap_toNat : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  ir_call (rdlAllocSpec c.m.Heap c.m.Block pa sa c.m.mallocStackNeed) with serPtr
  swap; · exact ⟨by rw [hcap_toNat]; omega, by rw [hcap_toNat]; omega,
    by decide, by rw [hcap_toNat]; change 1 ≤ cap; omega,
    by rw [hcap_toNat, hpaEq]; exact hbud.paCap,
    by rw [hcap_toNat, hsaEq]; exact hbud.saCap⟩
  simp only [hcap_toNat]
  ir_pure_left ⟨hserNe, _, _, hserBd⟩
  ir_steps; ir_branch hoom_ser
  · exfalso; simp [hserNe] at hoom_ser
  -- B15: init VecU8CapOwn at ab 0 + 208, write versionByte, call encoded_len again
  ir_alloca_split (c.ab 0 + 208#64), [16, 8, 56]
  have hser_sp1 := ptsToUninit_add (addr := serPtr) (m := 1) (n := cap - 1) (by omega)
  rw [show 1 + (cap - 1) = cap by omega] at hser_sp1
  ir_sep_rw [hser_sp1]
  ir_blk protoSignalMsgNew_ir_15
  rw [show c.ab 0 + BitVec.ofInt 64 288 + 18446744073709551536#64 = c.ab 0 + 208#64 by bv_omega,
    show c.ab 0 + BitVec.ofInt 64 288 + 18446744073709551552#64 = c.ab 0 + 224#64 by bv_omega]
  ir_call (wireSignalMessageEncodedLenSpec (c.ab 0 + 96#64) .full hdr) with wlen2
  swap; · exact ⟨rfl, by omega⟩
  ir_pure_left hwlen2; subst wlen2
  ir_steps
  ir_branch hhi
  · exfalso; rw [smNew_subPState_hi_false wireLen (by omega)] at hhi; cases hhi
  rw [smNew_ver_byte_orr4]
  ir_sep_apply (smNew_init_vec0 (c.ab 0 + 208#64) serPtr cap c.ver (by bv_omega)
    (by omega) hcap63.1 hserNe hserBd)
  have haddr_out : OptWireVecSlotAt (c.ab 0 + 96#64 + 0x48#64) .full hdr.addresses ⊢
      (∃ₛ aBuf aLen : BitVec 64,
        ⌜∀ ab_, c.serializedAddrs = some ab_ → aBuf = addrBufPtr ∧ aLen = addrLenWord⌝ ∗
        ptsToU64 (c.ab 0 + 168#64) .full addrCapWord ∗
        ptsToU64 (c.ab 0 + 176#64) .full aBuf ∗ ptsToU64 (c.ab 0 + 184#64) .full aLen) := by
    dsimp only [hdr]; rw [show c.ab 0 + 96#64 + 0x48#64 = c.ab 0 + 168#64 by bv_omega]
    cases ha : c.serializedAddrs with
    | none =>
      dsimp only [Option.map, OptWireVecSlotAt]
      refine sepExists_elim fun t => pure_sepConj_elim_left fun ⟨_, ht⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE t 0))
      refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE t 8))
      refine pure_sepConj_intro_left (fun _ hs => by cases hs) ?_
      rw [(ha0 ha).2, show (c.ab 0 + 168#64) + 8#64 = c.ab 0 + 176#64 by bv_omega,
        smNew_ptsTo_split16_2U64 (c.ab 0 + 176#64) t ht,
        show (c.ab 0 + 176#64) + 8#64 = c.ab 0 + 184#64 by bv_omega]; sep_perm
    | some ab_ =>
      dsimp only [Option.map, OptWireVecSlotAt]
      obtain ⟨_, hac, _, _, _, hal⟩ := haSome ab_ ha
      refine pure_sepConj_elim_left fun _ => ?_
      refine Entails.trans ?_ (sepExists_intro _ addrBufPtr)
      refine Entails.trans ?_ (sepExists_intro _ addrLenWord)
      refine pure_sepConj_intro_left (fun _ _ => ⟨rfl, rfl⟩) ?_
      rw [hac, hal, show (c.ab 0 + 168#64) + 8#64 = c.ab 0 + 176#64 by bv_omega,
        show (c.ab 0 + 168#64) + 16#64 = c.ab 0 + 184#64 by bv_omega]; sep_perm
  ir_sep_rw [show ProtoWireSignalMessageAt (c.ab 0 + 96#64) .full hdr =
    (⌜(c.ab 0 + 96#64).toNat + 0x70 ≤ 2 ^ 64⌝ ∗
      OptWireVecSlotAt (c.ab 0 + 96#64) .full hdr.ratchetKey ∗
      OptWireVecSlotAt (c.ab 0 + 96#64 + 0x18#64) .full hdr.ciphertext ∗
      OptWireVecSlotAt (c.ab 0 + 96#64 + 0x30#64) .full hdr.pqRatchet ∗
      OptWireVecSlotAt (c.ab 0 + 96#64 + 0x48#64) .full hdr.addresses ∗
      OptU32WordAt (c.ab 0 + 96#64 + 0x60#64) .full hdr.counter ∗
      OptU32WordAt (c.ab 0 + 96#64 + 0x68#64) .full hdr.previousCounter) from rfl]
  ir_pure_left _
  ir_sep_apply (smNew_optSlot_uninit (c.ab 0 + 96#64) hdr.ratchetKey)
  ir_sep_apply (smNew_optSlot_uninit (c.ab 0 + 96#64 + 0x18#64) hdr.ciphertext)
  ir_sep_apply (smNew_optSlot_uninit (c.ab 0 + 96#64 + 0x30#64) hdr.pqRatchet)
  ir_sep_apply (smNew_optU32_uninit (c.ab 0 + 96#64 + 0x60#64) c.counter)
  ir_sep_apply (smNew_optU32_uninit (c.ab 0 + 96#64 + 0x68#64) c.prevCounter)
  ir_sep_apply haddr_out
  ir_exists aBuf; ir_exists aLen; ir_pure_left haBufEq
  ir_alloca_reclaim (c.ab 0 + 72#64), 96
  ir_alloca_reclaim (c.ab 0 + 192#64), 16
  ir_sep_rw [smNew_u32_pair_of_pack (c.ab 0) c.counter c.prevCounter]
  -- B16..B26: encode fields 1..4 into VecU8CapOwn
  set bs0 : List (BitVec 8) := [versionByte c.ver]
  set bs1 : List (BitVec 8) := bs0 ++ encodeBytesField 1 (some c.srk.serialize)
  set bs2 : List (BitVec 8) := bs1 ++ encodeUint32Field 2 (some c.counter)
  set bs3 : List (BitVec 8) := bs2 ++ encodeUint32Field 3 (some c.prevCounter)
  set bs4 : List (BitVec 8) := bs3 ++ encodeBytesField 4 (some c.ct)
  set bs5 : List (BitVec 8) := bs4 ++ encodeBytesField 5 (if c.pqMsg.isEmpty then none else some c.pqMsg)
  set bs6 : List (BitVec 8) := bs5 ++ encodeBytesField 6 c.serializedAddrs
  have hbs6_eq : bs6 = serializeContent protoSignalCodec c.ver c.srk c.counter
      c.prevCounter c.ct c.pqMsg c.serializedAddrs := by
    dsimp only [bs6, bs5, bs4, bs3, bs2, bs1, bs0]
    unfold serializeContent protoSignalCodec CryptoVerification.LibsignalProtoCodec.encode
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hbs6_len : bs6.length = 1 + wireLen := by rw [hbs6_eq]; exact hcontent_len
  have hbs0_le : bs0.length + 1 ≤ cap := by simp [bs0, cap]
  -- Field 1: ratchetKey (33B)
  ir_blk protoSignalMsgNew_ir_16
  ir_branch hb16_br
  · exfalso; rw [smNew_sub_ne_zero cap 1 hcap63.1 (by omega)] at hb16_br; cases hb16_br
  ir_blk protoSignalMsgNew_ir_17
  ir_sep_apply (vecU8CapOwn_open_push1 (c.ab 0 + 208#64) serPtr cap bs0 hbs0_le)
  ir_pure_left _
  rw [show bs0.length = 1 from rfl]
  ir_blk protoSignalMsgNew_ir_18
  rw [show BitVec.zeroExtend 64 1#32 + 1#64 = BitVec.ofNat 64 (bs0.length + 1) from rfl,
    show BitVec.truncate 8 (10#32 : BitVec 32) = 0x0a#8 from rfl,
    show (1 + 1 : Nat) = bs0.length + 1 from rfl]
  ir_sep_rw [show ptsToU8 (serPtr + 1#64) .full 0x0a#8 =
    ptsTo (serPtr + BitVec.ofNat 64 bs0.length) .full [0x0a#8] from rfl]
  ir_sep_apply (vecU8CapOwn_close_push1 (c.ab 0 + 208#64) serPtr cap bs0 0x0a#8
    (by bv_omega) hbs0_le hcap63.1 hserNe hserBd)
  have hsrk_len : c.srk.serialize.length = 33 := smNew_pkSer_len c.srk
  have hf1_eq : encodeBytesField 1 (some c.srk.serialize) = [0x0a#8] ++ encodeVarint 33#64 ++ c.srk.serialize := by
    rw [encodeBytesField_eq_spqr rfl, hsrk_len]; rfl
  have hf1_len : (bs0 ++ [0x0a#8]).length + (encodeVarint 33#64).length + 33 ≤ cap := by
    have : bs1.length ≤ bs6.length := by dsimp only [bs6, bs5, bs4, bs3, bs2]; simp only [List.length_append]; omega
    dsimp only [bs1] at this; rw [hf1_eq] at this; simp only [List.length_append, hsrk_len] at this ⊢; omega
  ir_call (prostEncodeVarintCapSpec 33#64 (c.ab 0 + 208#64) serPtr cap (bs0 ++ [0x0a#8])) with _ev1
  swap; · exact ⟨rfl, rfl, by omega⟩
  set bs0a := (bs0 ++ [0x0a#8]) ++ encodeVarint 33#64
  have hbs0a_le : bs0a.length + 33 ≤ cap := by dsimp only [bs0a]; simp only [List.length_append] at hf1_len ⊢; omega
  ir_sep_apply (vecU8CapOwn_open_copy (c.ab 0 + 208#64) serPtr cap 33 bs0a hbs0a_le)
  ir_pure_left _
  ir_steps
  ir_branch hb18_br
  · exfalso; rw [smNew_append_bytes_check cap bs0a.length 33 hcap63.1 hbs0a_le] at hb18_br; cases hb18_br
  ir_blk protoSignalMsgNew_ir_19
  ir_branch hb19_br
  · exfalso; revert hb19_br; decide
  ir_blk protoSignalMsgNew_ir_20
  ir_call (memcpyUninitSpec .full c.srk.serialize) with _mc1
  swap; · exact ⟨by rw [hsrk_len]; rfl, smNew_bv64_add_bound serPtr bs0a.length 33 cap hserBd hbs0a_le, hrkBd⟩
  ir_pure_left _
  ir_steps
  rw [show BitVec.ofNat 64 bs0a.length + 33#64 = BitVec.ofNat 64 (bs0a.length + c.srk.serialize.length) by
    rw [hsrk_len]; simp [BitVec.ofNat_add]]
  ir_sep_rw [show ptsToUninit (serPtr + BitVec.ofNat 64 (bs0a.length + 33)) (cap - (bs0a.length + 33)) =
    ptsToUninit (serPtr + BitVec.ofNat 64 (bs0a.length + c.srk.serialize.length))
      (cap - (bs0a.length + c.srk.serialize.length)) by rw [hsrk_len]]
  ir_sep_apply (vecU8CapOwn_close_copy (c.ab 0 + 208#64) serPtr cap bs0a c.srk.serialize
    (by bv_omega) (by rw [hsrk_len]; exact hbs0a_le) (by omega) hcap63.1 hserNe hserBd)
  have hbs1_eq : bs0a ++ c.srk.serialize = bs1 := by dsimp only [bs0a, bs1]; rw [hf1_eq]; simp [List.append_assoc]
  rw [hbs1_eq, show bs0a.length + c.srk.serialize.length = bs1.length by rw [← List.length_append, hbs1_eq]]
  -- Field 2: counter
  ir_blk protoSignalMsgNew_ir_21
  have hbs1_lt : bs1.length < cap := by
    have : bs1.length ≤ bs6.length := by dsimp only [bs6, bs5, bs4, bs3, bs2]; simp only [List.length_append]; omega
    omega
  ir_branch hb21_br
  · exfalso; rw [smNew_sub_ne_zero cap bs1.length hcap63.1 hbs1_lt] at hb21_br; cases hb21_br
  ir_sep_apply (vecU8CapOwn_open_push1 (c.ab 0 + 208#64) serPtr cap bs1 (by omega))
  ir_pure_left _
  ir_blk protoSignalMsgNew_ir_22
  rw [show BitVec.ofNat 64 bs1.length + 1#64 = BitVec.ofNat 64 (bs1.length + 1) by simp [BitVec.ofNat_add]]
  ir_sep_apply (vecU8CapOwn_close_push1 (c.ab 0 + 208#64) serPtr cap bs1 0x10#8
    (by bv_omega) (by omega) hcap63.1 hserNe hserBd)
  have hf2_eq : encodeUint32Field 2 (some c.counter) = [0x10#8] ++ encodeVarint (c.counter.zeroExtend 64) := by
    rw [encodeUint32Field_eq_spqr rfl]; rfl
  have hbs2_le : (bs1 ++ [0x10#8]).length + (encodeVarint (c.counter.zeroExtend 64)).length ≤ cap := by
    have : bs2.length ≤ bs6.length := by dsimp only [bs6, bs5, bs4, bs3]; simp only [List.length_append]; omega
    dsimp only [bs2] at this; rw [hf2_eq] at this; simp only [List.length_append] at this ⊢; omega
  ir_call (prostEncodeVarintCapSpec (c.counter.zeroExtend 64) (c.ab 0 + 208#64) serPtr cap (bs1 ++ [0x10#8])) with _ev2
  swap; · exact ⟨rfl, rfl, hbs2_le⟩
  have hbs2_eq : (bs1 ++ [0x10#8]) ++ encodeVarint (c.counter.zeroExtend 64) = bs2 := by
    dsimp only [bs2]; rw [hf2_eq]; simp [List.append_assoc]
  rw [hbs2_eq]
  have hbs2_lt : bs2.length < cap := by
    have : bs2.length ≤ bs6.length := by dsimp only [bs6, bs5, bs4, bs3]; simp only [List.length_append]; omega
    omega
  ir_sep_apply (vecU8CapOwn_open_push1 (c.ab 0 + 208#64) serPtr cap bs2 (by omega))
  ir_pure_left _
  ir_steps
  ir_branch hb22_br
  · exfalso; rw [smNew_sub_ne_zero cap bs2.length hcap63.1 hbs2_lt] at hb22_br; cases hb22_br
  -- Field 3: prevCounter
  ir_blk protoSignalMsgNew_ir_23
  rw [show BitVec.ofNat 64 bs2.length + 1#64 = BitVec.ofNat 64 (bs2.length + 1) by simp [BitVec.ofNat_add]]
  ir_sep_apply (vecU8CapOwn_close_push1 (c.ab 0 + 208#64) serPtr cap bs2 0x18#8
    (by bv_omega) (by omega) hcap63.1 hserNe hserBd)
  have hf3_eq : encodeUint32Field 3 (some c.prevCounter) = [0x18#8] ++ encodeVarint (c.prevCounter.zeroExtend 64) := by
    rw [encodeUint32Field_eq_spqr rfl]; rfl
  have hbs3_le : (bs2 ++ [0x18#8]).length + (encodeVarint (c.prevCounter.zeroExtend 64)).length ≤ cap := by
    have : bs3.length ≤ bs6.length := by dsimp only [bs6, bs5, bs4]; simp only [List.length_append]; omega
    dsimp only [bs3] at this; rw [hf3_eq] at this; simp only [List.length_append] at this ⊢; omega
  ir_call (prostEncodeVarintCapSpec (c.prevCounter.zeroExtend 64) (c.ab 0 + 208#64) serPtr cap (bs2 ++ [0x18#8])) with _ev3
  swap; · exact ⟨by bv_omega, rfl, hbs3_le⟩
  have hbs3_eq : (bs2 ++ [0x18#8]) ++ encodeVarint (c.prevCounter.zeroExtend 64) = bs3 := by
    dsimp only [bs3]; rw [hf3_eq]; simp [List.append_assoc]
  rw [hbs3_eq]
  have hbs3_lt : bs3.length < cap := by
    have : bs3.length ≤ bs6.length := by dsimp only [bs6, bs5, bs4]; simp only [List.length_append]; omega
    omega
  ir_sep_apply (vecU8CapOwn_open_push1 (c.ab 0 + 208#64) serPtr cap bs3 (by omega))
  ir_pure_left _
  ir_steps
  ir_branch hb23_br
  · exfalso; rw [smNew_sub_ne_zero cap bs3.length hcap63.1 hbs3_lt] at hb23_br; cases hb23_br
  -- Field 4: ciphertext
  ir_blk protoSignalMsgNew_ir_24
  rw [show BitVec.ofNat 64 bs3.length + 1#64 = BitVec.ofNat 64 (bs3.length + 1) by simp [BitVec.ofNat_add]]
  ir_sep_apply (vecU8CapOwn_close_push1 (c.ab 0 + 208#64) serPtr cap bs3 0x22#8
    (by bv_omega) (by omega) hcap63.1 hserNe hserBd)
  have hf4_eq : encodeBytesField 4 (some c.ct) = [0x22#8] ++ encodeVarint (BitVec.ofNat 64 c.ct.length) ++ c.ct := by
    rw [encodeBytesField_eq_spqr rfl]; rfl
  have hf4_len : (bs3 ++ [0x22#8]).length + (encodeVarint (BitVec.ofNat 64 c.ct.length)).length + c.ct.length ≤ cap := by
    have : bs4.length ≤ bs6.length := by dsimp only [bs6, bs5]; simp only [List.length_append]; omega
    dsimp only [bs4] at this; rw [hf4_eq] at this; simp only [List.length_append] at this ⊢; omega
  ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 c.ct.length) (c.ab 0 + 208#64) serPtr cap (bs3 ++ [0x22#8])) with _ev4
  swap; · exact ⟨rfl, rfl, by omega⟩
  set bs3a := (bs3 ++ [0x22#8]) ++ encodeVarint (BitVec.ofNat 64 c.ct.length)
  have hbs3a_le : bs3a.length + c.ct.length ≤ cap := by
    dsimp only [bs3a]; simp only [List.length_append] at hf4_len ⊢; omega
  ir_sep_apply (vecU8CapOwn_open_copy (c.ab 0 + 208#64) serPtr cap c.ct.length bs3a hbs3a_le)
  ir_pure_left _
  ir_steps
  ir_branch hb24_br
  · exfalso; rw [smNew_append_bytes_check cap bs3a.length c.ct.length hcap63.1 hbs3a_le] at hb24_br; cases hb24_br
  have hb27 := smMut_b27_rest c rkPtr ctTmpPtr pqTmpPtr serPtr addrBufPtr aBuf aLen
    addrCapWord addrLenWord pqCapWord pa sa cap bs4 bs5 bs6 rfl rfl hbs6_eq
    (by omega) hcap63.1 (by omega) hrkNe hrkBd hct0 hctNz hpq0 hpqNz hserNe hserBd
    (fun hn => (ha0 hn).2) (fun ab2 hs2 => (haSome ab2 hs2).2) haBufEq
    (by rw [hpaEq]; exact hbud.paMac) (by rw [hsaEq]; exact hbud.saMac)
    (by rw [hpaEq]; exact hbud.paFin) (by rw [hsaEq]; exact hbud.saFin)
  ir_blk protoSignalMsgNew_ir_25
  by_cases hc0 : c.ct.length = 0
  · have hct_nil : c.ct = [] := List.eq_nil_of_length_eq_zero hc0
    ir_branch hb25_br
    swap; · exfalso; simp [hc0] at hb25_br
    have hbs4_app0 : bs3a = bs4 := by dsimp only [bs3a, bs4]; rw [hf4_eq, hct_nil]; simp [List.append_assoc]
    rw [hc0, Nat.add_zero, AtomSep.ptsToUninit_zero, hbs4_app0]
    ir_sep_apply (show (ptsToU64 (c.ab 0 + 208#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (c.ab 0 + 208#64 + 8#64) .full serPtr ∗
        ptsToU64 (c.ab 0 + 208#64 + 16#64) .full (BitVec.ofNat 64 bs4.length) ∗
        ptsTo serPtr .full bs4 ∗
        ptsToUninit (serPtr + BitVec.ofNat 64 bs4.length) (cap - bs4.length)) ⊢
        VecU8CapOwn (c.ab 0 + 208#64) serPtr cap bs4 by
      unfold VecU8CapOwn
      exact pure_sepConj_intro_left ⟨by bv_omega, by rw [← hbs4_app0]; omega,
        by omega, hcap63.1, hserNe, hserBd⟩ Entails.rfl)
    rw [← hc0]
    exact IRReaches.conseq (by unfold_ctx; simp only [SmNewMutCtx.ctOwn, hc0, ↓reduceIte]; sep_cancel) hb27
  · ir_branch hb25_br
    · exfalso; rw [smNew_ofNat_ne_zero c.ct.length c.hct63 hc0] at hb25_br; cases hb25_br
    ir_blk protoSignalMsgNew_ir_26
    ir_sep_rw [show c.ctOwn ctTmpPtr = (ptsTo ctTmpPtr .full c.ct ∗ c.m.Block ctTmpPtr c.ct.length) by
      simp [SmNewMutCtx.ctOwn, hc0]]
    have hct_toNat : (BitVec.ofNat 64 c.ct.length).toNat = c.ct.length := by
      have := c.hct63; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    ir_sep_rw [show ptsToUninit (serPtr + BitVec.ofNat 64 bs3a.length) c.ct.length =
      ptsToUninit (serPtr + BitVec.ofNat 64 bs3a.length) (BitVec.ofNat 64 c.ct.length).toNat by
      rw [hct_toNat]]
    ir_call (memcpyUninitSpec .full c.ct) with _mc4
    swap; · exact ⟨by rw [hct_toNat],
      by rw [hct_toNat]; exact smNew_bv64_add_bound serPtr bs3a.length c.ct.length cap hserBd hbs3a_le,
      by rw [hct_toNat]; exact (hctNz hc0).2⟩
    ir_pure_left _
    ir_steps
    rw [show BitVec.ofNat 64 bs3a.length + BitVec.ofNat 64 c.ct.length =
      BitVec.ofNat 64 (bs3a.length + c.ct.length) by simp [BitVec.ofNat_add]]
    ir_sep_apply (vecU8CapOwn_close_copy (c.ab 0 + 208#64) serPtr cap bs3a c.ct
      (by bv_omega) hbs3a_le (by omega) hcap63.1 hserNe hserBd)
    have hbs4_app : bs3a ++ c.ct = bs4 := by dsimp only [bs3a, bs4]; rw [hf4_eq]; simp [List.append_assoc]
    rw [hbs4_app, show bs3a.length + c.ct.length = bs4.length by rw [← List.length_append, hbs4_app]]
    exact IRReaches.conseq (by unfold_ctx; simp only [SmNewMutCtx.ctOwn, hc0, ↓reduceIte]; sep_cancel) hb27

-- Stage 1: B2/B7 -> B4/B5/B8 -> B9 (clone temp ct & pqMsg)
private theorem smMut_tmp_clones {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl)
    (rkPtr addrBufPtr addrCapWord addrLenWord : BitVec 64) (addrSome : Bool)
    (ha0 : c.serializedAddrs = none → addrSome = false ∧ addrCapWord = vecNoneNicheWord)
    (haSome : ∀ ab_, c.serializedAddrs = some ab_ → addrSome = true ∧ addrCapWord = 36#64 ∧
      addrBufPtr ≠ 0#64 ∧ addrBufPtr.toNat + 36 ≤ 2 ^ 64 ∧ ab_.length = 36 ∧ addrLenWord = 36#64)
    (hrkNe : rkPtr ≠ 0#64) (hrkBd : rkPtr.toNat + 33 ≤ 2 ^ 64) :
    let preP : SepProp :=
      c.preStack0 ∗ c.preAddrSlots addrCapWord addrBufPtr addrLenWord ∗
      ptsToUninit c.sretPtr 120 ∗ ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
      c.addrBuf addrBufPtr ∗ c.roFrame ∗
      c.m.Heap (smNewPaB c.physAvail (addrPhysOf addrSome))
        (smNewSaB c.slotsAvail (addrSlotsOf addrSome))
    (c.ct.length ≠ 0 → IRReaches protoSignalMsgNewIR (smNewMutCallees c.macFn c.m) c.ab c.postGoal 2
      [.i64 (BitVec.ofNat 64 c.ct.length), .i64 c.ctPtr, .i64 (BitVec.ofNat 64 c.pqMsg.length),
       .i64 (c.counter.zeroExtend 64), .i64 (c.prevCounter.zeroExtend 64), .i64 c.srkPtr,
       .i64 33#64, .i64 rkPtr, .i64 c.sretPtr] preP (tailPost := c.tailGoal)) ∧
    (c.ct.length = 0 → IRReaches protoSignalMsgNewIR (smNewMutCallees c.macFn c.m) c.ab c.postGoal 7
      [.i64 c.ctPtr, .i64 (BitVec.ofNat 64 c.pqMsg.length),
       .i64 (c.counter.zeroExtend 64), .i64 (c.prevCounter.zeroExtend 64), .i64 c.srkPtr,
       .i64 33#64, .i64 rkPtr, .i64 (BitVec.ofNat 64 c.ct.length), .i64 c.sretPtr]
      preP (tailPost := c.tailGoal)) := by
  intro preP
  have hctNw := c.hctNw; have hpqNw := c.hpqNw
  have hb_b := smNew_budgets_ok c.ct.length c.pqMsg.length 0 c.physAvail c.slotsAvail
    (addrPhysOf addrSome) (addrSlotsOf addrSome) (addrPhysOf_le addrSome)
    (addrSlotsOf_le addrSome) (by omega) c.hphys c.hslots
  have hb_pq_tmp : ∀ (ctTmpPtr : BitVec 64),
      (c.ct.length = 0 → ctTmpPtr = 1#64) →
      (c.ct.length ≠ 0 → ctTmpPtr ≠ 0#64 ∧ ctTmpPtr.toNat + c.ct.length ≤ 2 ^ 64) →
      let pqPre : SepProp :=
        c.preStack0 ∗ c.preAddrSlots addrCapWord addrBufPtr addrLenWord ∗
        ptsToUninit c.sretPtr 120 ∗ ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr 33 ∗
        c.ctOwn ctTmpPtr ∗ c.addrBuf addrBufPtr ∗ c.roFrame ∗
        c.m.Heap (smNewPaC c.ct.length c.physAvail (addrPhysOf addrSome))
          (smNewSaC c.ct.length c.slotsAvail (addrSlotsOf addrSome))
      (c.pqMsg.length ≠ 0 → IRReaches protoSignalMsgNewIR (smNewMutCallees c.macFn c.m) c.ab c.postGoal 4
        [.i64 (BitVec.ofNat 64 c.pqMsg.length), .i64 (c.counter.zeroExtend 64),
         .i64 (c.prevCounter.zeroExtend 64), .i64 c.srkPtr, .i64 33#64, .i64 rkPtr,
         .i64 (BitVec.ofNat 64 c.ct.length), .i64 ctTmpPtr, .i64 c.sretPtr, .i64 c.ctPtr]
        pqPre (tailPost := c.tailGoal)) ∧
      (c.pqMsg.length = 0 → IRReaches protoSignalMsgNewIR (smNewMutCallees c.macFn c.m) c.ab c.postGoal 8
        [.i64 (c.counter.zeroExtend 64), .i64 (c.prevCounter.zeroExtend 64), .i64 c.srkPtr,
         .i64 33#64, .i64 rkPtr, .i64 (BitVec.ofNat 64 c.ct.length), .i64 ctTmpPtr,
         .i64 c.ctPtr, .i64 (BitVec.ofNat 64 c.pqMsg.length), .i64 c.sretPtr, .i64 c.ctPtr]
        pqPre (tailPost := c.tailGoal)) := by
    intro ctTmpPtr hct0 hctNz pqPre
    constructor
    · intro hpq_ne
      dsimp only [pqPre]; unfold_ctx
      ir_blk protoSignalMsgNew_ir_4
      ir_call rustNoAllocShimSpec
      ir_steps
      have hpq_toNat : (BitVec.ofNat 64 c.pqMsg.length).toNat = c.pqMsg.length := by
        have := c.hpq63; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      ir_call (rdlAllocSpec c.m.Heap c.m.Block
        (smNewPaC c.ct.length c.physAvail (addrPhysOf addrSome))
        (smNewSaC c.ct.length c.slotsAvail (addrSlotsOf addrSome)) c.m.mallocStackNeed) with pqTmp
      swap; · exact ⟨by rw [hpq_toNat]; omega, by rw [hpq_toNat]; exact c.hpqMax,
        by decide, by rw [hpq_toNat]; change 1 ≤ c.pqMsg.length; omega,
        by rw [hpq_toNat]; exact hb_b.paPq, by rw [hpq_toNat]; exact hb_b.saPq⟩
      simp only [hpq_toNat]
      ir_pure_left ⟨hpqTmpNe, _, _, hpqTmpBd⟩
      ir_steps; ir_branch hoom_pq
      · exfalso; simp [hpqTmpNe] at hoom_pq
      ir_blk protoSignalMsgNew_ir_5
      ir_sep_rw [show ptsToUninit pqTmp c.pqMsg.length =
        ptsToUninit pqTmp (BitVec.ofNat 64 c.pqMsg.length).toNat by rw [hpq_toNat]]
      ir_call (memcpyUninitSpec c.dqPq c.pqMsg) with _mc
      ir_steps
      exact IRReaches.conseq (by unfold_ctx; simp only [SmNewMutCtx.pqOwn, hpq_ne, ↓reduceIte]; sep_cancel)
        (smMut_b9_wire c rkPtr ctTmpPtr pqTmp addrBufPtr (BitVec.ofNat 64 c.pqMsg.length)
          addrCapWord addrLenWord addrSome
          (smNewPaC c.ct.length c.physAvail (addrPhysOf addrSome) - mallocPhysCost c.pqMsg.length)
          (smNewSaC c.ct.length c.slotsAvail (addrSlotsOf addrSome) - mallocSlotsCost c.pqMsg.length)
          ha0 haSome hrkNe hrkBd hct0 hctNz
          (fun h => absurd h hpq_ne) (fun _ => ⟨rfl, hpqTmpNe, hpqTmpBd⟩)
          (by dsimp only [smNewPaD]; simp [hpq_ne]) (by dsimp only [smNewSaD]; simp [hpq_ne]))
    · intro hpq_0
      dsimp only [pqPre]
      ir_blk protoSignalMsgNew_ir_8
      exact IRReaches.conseq (by simp only [SmNewMutCtx.pqOwn, hpq_0, ↓reduceIte]; sep_cancel)
        (smMut_b9_wire c rkPtr ctTmpPtr c.ctPtr addrBufPtr vecNoneNicheWord addrCapWord
          addrLenWord addrSome
          (smNewPaC c.ct.length c.physAvail (addrPhysOf addrSome))
          (smNewSaC c.ct.length c.slotsAvail (addrSlotsOf addrSome))
          ha0 haSome hrkNe hrkBd hct0 hctNz (fun _ => rfl) (fun h => absurd hpq_0 h)
          (by dsimp only [smNewPaD]; simp [hpq_0]) (by dsimp only [smNewSaD]; simp [hpq_0]))
  constructor
  · intro hct_ne
    dsimp only [preP]; unfold_ctx
    ir_blk protoSignalMsgNew_ir_2
    ir_call rustNoAllocShimSpec
    ir_steps
    have hct_toNat : (BitVec.ofNat 64 c.ct.length).toNat = c.ct.length := by
      have := c.hct63; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    ir_call (rdlAllocSpec c.m.Heap c.m.Block
      (smNewPaB c.physAvail (addrPhysOf addrSome))
      (smNewSaB c.slotsAvail (addrSlotsOf addrSome)) c.m.mallocStackNeed) with ctTmp
    swap; · exact ⟨by rw [hct_toNat]; omega, by rw [hct_toNat]; exact c.hctMax,
      by decide, by rw [hct_toNat]; change 1 ≤ c.ct.length; omega,
      by rw [hct_toNat]; exact hb_b.paCt, by rw [hct_toNat]; exact hb_b.saCt⟩
    simp only [hct_toNat]
    ir_pure_left ⟨hctTmpNe, _, _, hctTmpBd⟩
    ir_steps; ir_branch hoom_ct
    · exfalso; simp [hctTmpNe] at hoom_ct
    ir_blk protoSignalMsgNew_ir_3
    ir_sep_rw [show ptsToUninit ctTmp c.ct.length =
      ptsToUninit ctTmp (BitVec.ofNat 64 c.ct.length).toNat by rw [hct_toNat]]
    ir_call (memcpyUninitSpec c.dqCt c.ct) with _mc
    ir_steps
    by_cases hp0 : c.pqMsg.length = 0
    · ir_branch hp_br
      · exact IRReaches.conseq
          (by unfold_ctx; simp only [SmNewMutCtx.ctOwn, hct_ne, smNewPaC, smNewSaC, ↓reduceIte]; sep_cancel)
          ((hb_pq_tmp ctTmp (fun h => absurd h hct_ne) (fun _ => ⟨hctTmpNe, hctTmpBd⟩)).2 hp0)
      · exfalso; simp [hp0] at hp_br
    · ir_branch hp_br
      · exfalso; rw [smNew_ofNat_ne_zero c.pqMsg.length c.hpq63 hp0] at hp_br; cases hp_br
      exact IRReaches.conseq
        (by unfold_ctx; simp only [SmNewMutCtx.ctOwn, hct_ne, smNewPaC, smNewSaC, ↓reduceIte]; sep_cancel)
        ((hb_pq_tmp ctTmp (fun h => absurd h hct_ne) (fun _ => ⟨hctTmpNe, hctTmpBd⟩)).1 hp0)
  · intro hct_0
    dsimp only [preP]
    ir_blk protoSignalMsgNew_ir_7
    by_cases hp0 : c.pqMsg.length = 0
    · ir_branch hp_br
      · exfalso; simp [hp0] at hp_br
      exact IRReaches.conseq
        (by simp only [SmNewMutCtx.ctOwn, hct_0, smNewPaC, smNewSaC, ↓reduceIte]; sep_cancel)
        ((hb_pq_tmp 1#64 (fun _ => rfl) (fun h => absurd hct_0 h)).2 hp0)
    · ir_branch hp_br
      · exact IRReaches.conseq
          (by simp only [SmNewMutCtx.ctOwn, hct_0, smNewPaC, smNewSaC, ↓reduceIte]; sep_cancel)
          ((hb_pq_tmp 1#64 (fun _ => rfl) (fun h => absurd hct_0 h)).1 hp0)
      · exfalso
        have hnz := smNew_ofNat_ne_zero c.pqMsg.length c.hpq63 hp0
        simp at hp_br; simp [hp_br] at hnz

-- Stage 0a: B6 (localAddrOptPtr = 0 -> serializedAddrs = none)
private theorem smMut_b6_run {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl) (hnone : c.serializedAddrs = none) :
    IRReaches protoSignalMsgNewIR (smNewMutCallees c.macFn c.m) c.ab c.postGoal 6
      [.i64 c.srkPtr, .i64 (BitVec.ofNat 64 c.ct.length), .i64 c.ctPtr,
       .i64 (BitVec.ofNat 64 c.pqMsg.length), .i64 (c.counter.zeroExtend 64),
       .i64 (c.prevCounter.zeroExtend 64), .i64 c.sretPtr]
      (c.preStack0 ∗ ptsToUninit (c.ab 0 + 72#64) 24 ∗ ptsToUninit (c.ab 0 + 96#64) 192 ∗
        ptsToUninit c.sretPtr 120 ∗ c.roFrame ∗ c.m.Heap c.physAvail c.slotsAvail)
      (tailPost := c.tailGoal) := by
  have hb_f := smNew_budgets_ok c.ct.length c.pqMsg.length 0 c.physAvail c.slotsAvail
    0 0 (by decide) (by decide) (by omega) c.hphys c.hslots
  unfold_ctx
  ir_alloca_split (c.ab 0 + 72#64), [8, 8, 8]
  ir_materialize_uninit (c.ab 0 + 80#64), padA, hpadA
  ir_materialize_uninit (c.ab 0 + 88#64), padB, hpadB
  ir_sep_rw [smNew_ptsToU64_of_len8 (c.ab 0 + 80#64) padA hpadA]
  ir_sep_rw [smNew_ptsToU64_of_len8 (c.ab 0 + 88#64) padB hpadB]
  ir_blk protoSignalMsgNew_ir_6
  ir_call (publicKeySerializeSpec c.m c.srkPtr c.dqSrk c.srk c.physAvail c.slotsAvail)
    with rkPtr rkLen
  ir_sep_rw [show BoxSliceRegsOwn c.m.Block rkPtr rkLen c.srk.serialize =
    (⌜c.srk.serialize.length < 2 ^ 63 ∧ rkPtr ≠ 0#64 ∧
      rkPtr.toNat + c.srk.serialize.length ≤ 2 ^ 64 ∧
      rkLen = BitVec.ofNat 64 c.srk.serialize.length⌝ ∗
    (if c.srk.serialize.length = 0 then emp else
      ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr c.srk.serialize.length)) from rfl]
  ir_pure_left ⟨_, hrkNe, hrkBd, hrkLen⟩
  have h33 : c.srk.serialize.length = 33 := smNew_pkSer_len c.srk
  rw [h33] at hrkBd hrkLen ⊢; subst hrkLen
  simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
  ir_steps
  have hcl := smMut_tmp_clones c rkPtr (word64OfBytesLE padA 0) vecNoneNicheWord
    (word64OfBytesLE padB 0) false (fun _ => ⟨rfl, rfl⟩)
    (fun _ hs => by rw [hnone] at hs; cases hs) hrkNe hrkBd
  by_cases hc0 : c.ct.length = 0
  · ir_branch hb6_ct
    · exfalso; simp [hc0] at hb6_ct
    exact IRReaches.conseq
      (by unfold_ctx; simp only [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, hnone, smNewPaB, smNewSaB,
            addrPhysOf, addrSlotsOf, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]; sep_cancel)
      (hcl.2 hc0)
  · ir_branch hb6_ct
    · exact IRReaches.conseq
        (by unfold_ctx; simp only [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, hnone, smNewPaB, smNewSaB,
              addrPhysOf, addrSlotsOf, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]; sep_cancel)
        (hcl.1 hc0)
    · exfalso
      have hnz := smNew_ofNat_ne_zero c.ct.length c.hct63 hc0
      simp at hb6_ct; simp [hb6_ct] at hnz

-- Stage 0b: B1 (localAddrOptPtr ≠ 0 -> call serialize_addresses)
private theorem smMut_b1_run {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (c : @SmNewMutCtx onExit pl) (dqL dqR : Dfrac) (lName rName : List (BitVec 8))
    (lDev rDev : BitVec 32)
    (hser : c.serializedAddrs = serializeProtocolAddresses uuidTryParse lName lDev rName rDev)
    (hpackAddr : (ProtocolAddressOwn c.m.Block c.localAddrOptPtr dqL lName lDev ∗
      ProtocolAddressOwn c.m.Block c.remoteAddrPtr dqR rName rDev) ⊢ c.addrOwn) :
    IRReaches protoSignalMsgNewIR (smNewMutCallees c.macFn c.m) c.ab c.postGoal 1
      [.i64 c.localAddrOptPtr, .i64 c.remoteAddrPtr, .i64 c.srkPtr,
       .i64 (BitVec.ofNat 64 c.ct.length), .i64 c.ctPtr, .i64 (BitVec.ofNat 64 c.pqMsg.length),
       .i64 (c.counter.zeroExtend 64), .i64 (c.prevCounter.zeroExtend 64), .i64 c.sretPtr]
      (c.preStack0 ∗ ptsToUninit (c.ab 0 + 72#64) 24 ∗ ptsToUninit (c.ab 0 + 96#64) 192 ∗
        ptsToUninit c.sretPtr 120 ∗ ptsTo c.macKeyPtr c.dqMac (keyToBytes32 c.macKey) ∗
        ProtocolAddressOwn c.m.Block c.localAddrOptPtr dqL lName lDev ∗
        ProtocolAddressOwn c.m.Block c.remoteAddrPtr dqR rName rDev ∗
        PublicKeyAt c.srkPtr c.dqSrk c.srk ∗ ptsTo c.ctPtr c.dqCt c.ct ∗
        IdentityKeyAt c.localIkPtr c.dqLik c.localIk ∗
        IdentityKeyAt c.remoteIkPtr c.dqRik c.remoteIk ∗
        ptsTo c.pqMsgPtr c.dqPq c.pqMsg ∗ c.m.Heap c.physAvail c.slotsAvail)
      (tailPost := c.tailGoal) := by
  have hab0_bd := c.hab0_bd
  have hb_t := smNew_budgets_ok c.ct.length c.pqMsg.length 0 c.physAvail c.slotsAvail
    (mallocPhysCost 36) (mallocSlotsCost 36) smNew_mallocPhys36_le (mallocSlotsCost_le_32 36)
    (by omega) c.hphys c.hslots
  have hb_f := smNew_budgets_ok c.ct.length c.pqMsg.length 0 c.physAvail c.slotsAvail
    0 0 (by decide) (by decide) (by omega) c.hphys c.hslots
  ir_blk protoSignalMsgNew_ir_1
  ir_call (serializeAddressesSpec c.m (c.ab 0 + 72#64) c.localAddrOptPtr c.remoteAddrPtr
    dqL dqR lName rName lDev rDev c.physAvail c.slotsAvail)
  swap; · exact ⟨rfl, rfl, rfl, by bv_omega, hb_t.paAddr, hb_t.saAddr⟩
  ir_sep_apply hpackAddr
  rw [← hser]
  cases ha : c.serializedAddrs with
  | none =>
    dsimp only [SerializeAddressesPost]
    ir_exists tail16; ir_pure_left ⟨_, htail16⟩
    ir_sep_rw [show ptsTo (c.ab 0 + 72#64 + 8#64) .full tail16 =
      (ptsToU64 (c.ab 0 + 80#64) .full (word64OfBytesLE tail16 0) ∗
        ptsToU64 (c.ab 0 + 88#64) .full (word64OfBytesLE tail16 8)) by
      rw [show c.ab 0 + 72#64 + 8#64 = c.ab 0 + 80#64 by bv_omega,
        smNew_ptsTo_split16_2U64 (c.ab 0 + 80#64) tail16 htail16,
        show (c.ab 0 + 80#64) + 8#64 = c.ab 0 + 88#64 by bv_omega]]
    ir_steps
    ir_call (publicKeySerializeSpec c.m c.srkPtr c.dqSrk c.srk c.physAvail c.slotsAvail)
      with rkPtr rkLen
    ir_sep_rw [show BoxSliceRegsOwn c.m.Block rkPtr rkLen c.srk.serialize =
      (⌜c.srk.serialize.length < 2 ^ 63 ∧ rkPtr ≠ 0#64 ∧
        rkPtr.toNat + c.srk.serialize.length ≤ 2 ^ 64 ∧
        rkLen = BitVec.ofNat 64 c.srk.serialize.length⌝ ∗
      (if c.srk.serialize.length = 0 then emp else
        ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr c.srk.serialize.length)) from rfl]
    ir_pure_left ⟨_, hrkNe, hrkBd, hrkLen⟩
    have h33 : c.srk.serialize.length = 33 := smNew_pkSer_len c.srk
    rw [h33] at hrkBd hrkLen ⊢; subst hrkLen
    simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
    ir_steps
    have hcl := smMut_tmp_clones c rkPtr (word64OfBytesLE tail16 0) vecNoneNicheWord
      (word64OfBytesLE tail16 8) false (fun _ => ⟨rfl, rfl⟩)
      (fun _ hs => by rw [ha] at hs; cases hs) hrkNe hrkBd
    by_cases hc0 : c.ct.length = 0
    · ir_branch hb1_ct
      · exact IRReaches.conseq
          (by unfold_ctx; simp only [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, ha, smNewPaB, smNewSaB,
                addrPhysOf, addrSlotsOf, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]; sep_cancel)
          (hcl.2 hc0)
      · exfalso; simp [hc0] at hb1_ct
    · ir_branch hb1_ct
      · exfalso; rw [smNew_ofNat_ne_zero c.ct.length c.hct63 hc0] at hb1_ct; cases hb1_ct
      exact IRReaches.conseq
        (by unfold_ctx; simp only [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, ha, smNewPaB, smNewSaB,
              addrPhysOf, addrSlotsOf, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]; sep_cancel)
        (hcl.1 hc0)
  | some ab_ =>
    dsimp only [SerializeAddressesPost]
    ir_exists addrBufPtr; ir_pure_left ⟨_, hab36, habNe, habBd⟩
    ir_steps
    ir_call (publicKeySerializeSpec c.m c.srkPtr c.dqSrk c.srk
      (c.physAvail - mallocPhysCost 36) (c.slotsAvail - mallocSlotsCost 36)) with rkPtr rkLen
    ir_sep_rw [show BoxSliceRegsOwn c.m.Block rkPtr rkLen c.srk.serialize =
      (⌜c.srk.serialize.length < 2 ^ 63 ∧ rkPtr ≠ 0#64 ∧
        rkPtr.toNat + c.srk.serialize.length ≤ 2 ^ 64 ∧
        rkLen = BitVec.ofNat 64 c.srk.serialize.length⌝ ∗
      (if c.srk.serialize.length = 0 then emp else
        ptsTo rkPtr .full c.srk.serialize ∗ c.m.Block rkPtr c.srk.serialize.length)) from rfl]
    ir_pure_left ⟨_, hrkNe, hrkBd, hrkLen⟩
    have h33 : c.srk.serialize.length = 33 := smNew_pkSer_len c.srk
    rw [h33] at hrkBd hrkLen ⊢; subst hrkLen
    simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
    ir_sep_rw [show ptsToU64 (c.ab 0 + 72#64 + 8#64) .full addrBufPtr =
      ptsToU64 (c.ab 0 + 80#64) .full addrBufPtr by
      rw [show (c.ab 0 + 72#64) + 8#64 = c.ab 0 + 80#64 by bv_omega]]
    ir_sep_rw [show ptsToU64 (c.ab 0 + 72#64 + 16#64) .full 36#64 =
      ptsToU64 (c.ab 0 + 88#64) .full 36#64 by
      rw [show (c.ab 0 + 72#64) + 16#64 = c.ab 0 + 88#64 by bv_omega]]
    ir_steps
    have hcl := smMut_tmp_clones c rkPtr addrBufPtr 36#64 36#64 true
      (fun hn => by rw [ha] at hn; cases hn)
      (fun ab2 hs2 => by rw [ha] at hs2; cases hs2; exact ⟨rfl, rfl, habNe, habBd, hab36, rfl⟩)
      hrkNe hrkBd
    by_cases hc0 : c.ct.length = 0
    · ir_branch hb1_ct
      · exact IRReaches.conseq
          (by unfold_ctx; simp only [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, ha, smNewPaB, smNewSaB,
                addrPhysOf, addrSlotsOf, ↓reduceIte]; sep_cancel)
          (hcl.2 hc0)
      · exfalso; simp [hc0] at hb1_ct
    · ir_branch hb1_ct
      · exfalso; rw [smNew_ofNat_ne_zero c.ct.length c.hct63 hc0] at hb1_ct; cases hb1_ct
      exact IRReaches.conseq
        (by unfold_ctx; simp only [SmNewMutCtx.addrBuf, smNewOptAddrBufOwn, ha, smNewPaB, smNewSaB,
              addrPhysOf, addrSlotsOf, ↓reduceIte]; sep_cancel)
        (hcl.1 hc0)

/-! ## 3. Core `P032` `SignalMessage::new` Proof via VDec (`0-sorry`) -/

set_option maxRecDepth 20000 in
theorem signal_message_new_mutant_core_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (macFn : IdentityKey → IdentityKey → BitVec 256 → List (BitVec 8) →
      List (BitVec 8))
    (hmacLen8 : ∀ sIk rIk mk msg, (macFn sIk rIk mk msg).length = 8)
    (m : MallocngIface onExit pl)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
      pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail : Nat)
    (haddr : ValidOtrAddrOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr
      serializedAddrs addrOwn)
    (hcode : ctx ⊢ CodeAtomLoaded signalMessageNewAtom pl)
    (hnoVen : ∀ off, pl.veneerAt signalMessageNewAtom.id off = none)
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
        (computeMacSpecOf macFn (fun bs => 1 ≤ bs.length) m sretPtr sIkPtr
          rIkPtr mkPtr msgPtr dqS dqR dqK dqM sIk rIk mk msg pa sa))
    (hserAddr : ∀ sretPtr sPtr rPtr dqS dqR sName rName sDev rDev pa sa,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtomId)
        ctx
        (serializeAddressesSpec m sretPtr sPtr rPtr dqS dqR sName rName sDev
          rDev pa sa))
    (hencLen : ∀ ptr dq hdr,
      AbiCallOk onExit
        (pl.atomAddr
          rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId)
        ctx (wireSignalMessageEncodedLenSpec ptr dq hdr)) :
    AbiCallOk onExit (pl.atomAddr signalMessageNewAtom.id) ctx
      (signalMessageNewCallSpecOf (smNewOfMac macFn) m.Heap m.Block macKeyPtr
        localAddrOptPtr remoteAddrPtr srkPtr
        ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
        ver macKey addrOwn
        serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
        physAvail slotsAvail (signalMessageNewPhysNeed ct.length pqMsg.length)
        smNewSlotsNeed (smNewStackNeed m)) := by
  let mcs := smNewStackNeed m - 416
  let hintsMcs := { protoSignalMsgNewHints with layout := {
    protoSignalMsgNewHints.layout with maxCalleeStack := mcs } }
  let irSpec := smNewIRSpec
    (smNewOfMac macFn ver macKey serializedAddrs srk counter prevCounter ct
      localIk remoteIk pqMsg)
    m.Heap m.Block macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
    localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
    ver macKey addrOwn srk counter prevCounter ct pqMsg localIk remoteIk
    physAvail slotsAvail
  let abiSpec := signalMessageNewCallSpecOf (smNewOfMac macFn) m.Heap m.Block
    macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
    ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
    ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
    physAvail slotsAvail (signalMessageNewPhysNeed ct.length pqMsg.length)
    smNewSlotsNeed (smNewStackNeed m)
  have hbridge : VDec.Lift.FnAbiBridgeStack hintsMcs
      (protoSignalMsgNewHints.blockIns[0]'(by decide)) irSpec abiSpec :=
    smNew_abiBridgeStack m hintsMcs (protoSignalMsgNewHints.blockIns[0]'(by decide))
      (smNewOfMac macFn) macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr
      localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
      ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk
      physAvail slotsAvail rfl rfl rfl (by dsimp only [hintsMcs, mcs, protoSignalMsgNewHints]; unfold smNewStackNeed; omega)
  refine liftFnAtom_sound_alloca_tail_stack signalMessageNewAtom protoSignalMsgNewMachCFG
    hintsMcs protoSignalMsgNewIR (smNewMutCallees macFn m) irSpec abiSpec
    (protoSignalMsgNewHints.blockIns[0]'(by decide)) hcode
    (checkFnDecompiled_withMaxCalleeStack mcs protoSignalMsgNew_decompiled)
    (allBlockIn64_withMaxCalleeStack mcs protoSignalMsgNew_all64) rfl
    (sm_new_mut_callees_ok macFn m hnoVen halloc hdealloc hshim hpkSer hmemcpy
      hencVar hmacOk hserAddr hencLen)
    hbridge ?_
    (halign := by dsimp only [hintsMcs, VDec.Lift.FrameLayout.allAllocasAligned8]; decide)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
  intro ab args hab
  dsimp only [irSpec, smNewIRSpec]
  rw [show VDec.IR.allocasUninit ab protoSignalMsgNewIR.allocas 0 = ptsToUninit (ab 0) 288 ∗ emp from rfl]
  ir_exists w6; ir_exists w7
  ir_pure_left ⟨hargs, hw6, hw7, hmacNw, hctNw, hpqNw, hsretAl, hsret120, hlenMax, hphys, hslots⟩
  subst hargs
  have hab0_bd : (ab 0).toNat + 288 ≤ 2 ^ 64 := by
    have h := (hab 0 288 (by simp [protoSignalMsgNewIR])).2.2
    dsimp [Arm64.USER_VA_LIMIT] at h; omega
  let c : @SmNewMutCtx onExit pl :=
    { macFn, hmacLen8, m, ab, macKeyPtr, localAddrOptPtr, remoteAddrPtr, srkPtr, ctPtr,
      localIkPtr, remoteIkPtr, pqMsgPtr, sretPtr, dqMac, dqSrk, dqCt, dqLik, dqRik, dqPq,
      ver, macKey, addrOwn, serializedAddrs, srk, counter, prevCounter, ct, pqMsg,
      localIk, remoteIk, physAvail, slotsAvail, hmacNw, hctNw, hpqNw, hsret120,
      hlenMax, hphys, hslots, hab0_bd }
  ir_alloca_split (ab 0), [16, 8, 8, 16, 4, 4, 8, 8, 24, 192]
  ir_blk protoSignalMsgNew_ir_0
  rw [hw6, hw7, smNew_ver_trunc32_zext64]
  rcases haddr with ⟨h0, hnone, _⟩ | ⟨hne, dqL, dqR, lName, rName, lDev, rDev, hser, haeq⟩ | haeq
  · ir_branch hb0
    · exact IRReaches.conseq (by unfold_ctx; sep_cancel) (smMut_b6_run c hnone)
    · exfalso; simp [h0] at hb0
  · ir_branch hb0
    · exfalso; simp [hne] at hb0
    ir_sep_rw [haeq]
    exact IRReaches.conseq (by unfold_ctx; sep_cancel)
      (smMut_b1_run c dqL dqR lName rName lDev rDev hser (Entails.of_eq haeq.symm))
  · by_cases h0 : localAddrOptPtr = 0#64
    · ir_branch hb0
      swap; · exfalso; simp [h0] at hb0
      have hnone_of : OtrAddressesOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr
          serializedAddrs ⊢
          (⌜serializedAddrs = none⌝ ∗
            OtrAddressesOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr serializedAddrs) := by
        unfold OtrAddressesOwn; simp only [h0, ↓reduceIte]
        refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
        exact pure_sepConj_elim_left fun hn => pure_sepConj_intro_left hn (AtomSep.pure_intro hn)
      ir_sep_rw [haeq]; ir_sep_apply hnone_of; ir_pure_left hnone; ir_sep_rw [← haeq]
      exact IRReaches.conseq (by unfold_ctx; sep_cancel) (smMut_b6_run c hnone)
    · ir_branch hb0
      · exfalso; simp [h0] at hb0
      ir_sep_rw [haeq]
      ir_sep_rw [show OtrAddressesOwn m.Block uuidTryParse localAddrOptPtr remoteAddrPtr
          serializedAddrs =
        (∃ₛ dqL dqR : Dfrac, ∃ₛ lName rName : List (BitVec 8), ∃ₛ lDev rDev : BitVec 32,
          ⌜serializedAddrs = serializeProtocolAddresses uuidTryParse lName lDev rName rDev⌝ ∗
          ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
          ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev) by
        unfold OtrAddressesOwn; simp only [h0, ↓reduceIte]]
      ir_exists dqL; ir_exists dqR; ir_exists lName; ir_exists rName; ir_exists lDev; ir_exists rDev
      ir_pure_left hser
      have hpack : (ProtocolAddressOwn m.Block localAddrOptPtr dqL lName lDev ∗
          ProtocolAddressOwn m.Block remoteAddrPtr dqR rName rDev) ⊢ addrOwn := by
        rw [haeq]; unfold OtrAddressesOwn; simp only [h0, ↓reduceIte]
        refine Entails.trans ?_ (sepExists_intro _ dqL)
        refine Entails.trans ?_ (sepExists_intro _ dqR)
        refine Entails.trans ?_ (sepExists_intro _ lName)
        refine Entails.trans ?_ (sepExists_intro _ rName)
        refine Entails.trans ?_ (sepExists_intro _ lDev)
        refine Entails.trans ?_ (sepExists_intro _ rDev)
        exact pure_sepConj_intro_left hser Entails.rfl
      exact IRReaches.conseq (by unfold_ctx; sep_cancel) (smMut_b1_run c dqL dqR lName rName lDev rDev hser hpack)

end BugInjection.Proofs.Computational.Tier1a.SignalMsgNewMutant
