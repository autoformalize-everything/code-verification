/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.CryptoHmac
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a
public import LibsignalBinary.Proofs.Protocol.DropGlue
public import BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMkDecomp
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import BugInjection.Proofs.Computational.Tier1a.VDecMutCommon

/-!
# `Natural/Bug22` `RatchetState::consume_message_key` Proof (`Bug22ConsumeMk`)

Proves the `0-sorry` straight-line `AbiCallOk` contract for the mutated
`RatchetState::consume_message_key` (`bug22ConsumeMkAtom`) under `Natural/Bug22`
when `counter = ck.index` and `theirEk` is present in `rs.receiverChains`.

The bug fails to advance the receiver `ChainKey` after deriving message keys,
writing the unchanged `ck` back into `receiverChains[idx].chainKey`. Zero
`Protocol*Ctx` or `ProtocolPlacementCore` dependencies.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false

namespace BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CodeAtomLoaded Dfrac Entails SepPersistent SepProp emp
  ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToU8 ptsToUninit ptsToUninit_add
  ptsTo_append ptsTo_uninit_of_full pure_sepConj_intro_left sepConj_mono_left
  sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec
  rustNoAllocShimSym
)
open CryptoGames.HMAC (hmacWith keyToBytes32)
open CryptoGames.Ratchet (messageKeySeed)
open CryptoGames.LibsignalSession (
  ChainKey MessageKeyGenerator MessageType PublicKey RatchetState ReceiverChain
  ShaCompress SignalProtocolError
)
open LibsignalBinary.Generated.Protocol (
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
  rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ChainKeyAt OptProtoChainKeyOwn OptSenderChainAt ProtoChainData ProtoChainOwn
  ProtoChainSliceOwn PublicKeyAt RatchetStateOwn RustVecU8Own
  VecProtoChainOwn VecProtoMessageKeyOwn messageTypeByte vecNoneNicheWord
)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmacSha256Spec)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacWith_length)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  MessageKeyGenVal MessageKeyGenValOwn
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  ConsumeMessageKeyResultOwn FindIdxRetRegs findIdx_lt_length
  findReceiverChainIndexSpec protoChainSliceOwn_split
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (
  pack_ratchetState_full protoChainSliceOwn_set ratchetConsumeMkPhysNeed
  ratchetConsumeMkSlotsNeed ratchetConsumeMkStackNeed
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (slt_one_eq_true_iff)
open BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMkDecomp
open BugInjection.Proofs.Computational.Tier1a.VDecMutCommon
open VDec.IR (AllocaId CalleeEnv IRReaches allocasUninit)
open VDec.Lift (
  OnlyArgsRetsSret abiCallPostSret abiCallSpec calleeAbiEnv_ofList
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_data calleeEnvOfList
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds
)

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

/-- Parameterized `RatchetState::consume_message_key` `AbiSpec` over any
evaluator `eval`. -/
def ratchetConsumeMessageKeySpecOf
    (eval : PublicKey → ChainKey → BitVec 32 → MessageType → RatchetState →
      Except SignalProtocolError MessageKeyGenerator × RatchetState)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64)
    (dqEk dqCk dqAddr : Dfrac) (rs : RatchetState) (theirEk : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = rsPtr ∧ rb.x1 = theirEkPtr ∧ rb.x2 = ckPtr ∧
      rb.x3.truncate 32 = counter ∧ rb.x4.truncate 8 = messageTypeByte msgType ∧
      rb.x5 = addrStrPtr ∧ rb.x6 = BitVec.ofNat 64 addrStr.length ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      addrStr.length < 2 ^ 63 ∧ addrStrPtr.toNat + addrStr.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x58 ∗
    RatchetStateOwn block rsPtr .full rs ∗
    PublicKeyAt theirEkPtr dqEk theirEk ∗
    ChainKeyAt ckPtr dqCk ck ∗
    ptsTo addrStrPtr dqAddr addrStr ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let (res, rs') := eval theirEk ck counter msgType rs
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ConsumeMessageKeyResultOwn block sretPtr .full
        (res.map MessageKeyGenVal.seed) ∗
      RatchetStateOwn block rsPtr .full rs' ∗
      PublicKeyAt theirEkPtr dqEk theirEk ∗
      ptsToUninit ckPtr 36 ∗
      ptsTo addrStrPtr dqAddr addrStr ∗
      heap pa sa

#derive_abi_frames ratchetConsumeMessageKeySpecOf

/-- Pure `Natural/Bug22` `consume_message_key` evaluator: on `counter = ck.index`
and matching receiver chain, derives `ck.messageKeys F` but persists unchanged
`ck` instead of `ck.next`. -/
def bug22ConsumeMkEval (F : ShaCompress) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (rs : RatchetState) :
    Except SignalProtocolError MessageKeyGenerator × RatchetState :=
  if counter = ck.index then
    match rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) with
    | some idx =>
      match rs.receiverChains[idx]? with
      | some rc =>
        (.ok (ck.messageKeys F),
         { rs with receiverChains :=
             rs.receiverChains.set idx { rc with chainKey := some ck } })
      | none => RatchetState.consumeMessageKey F theirEk ck counter msgType rs
    | none => RatchetState.consumeMessageKey F theirEk ck counter msgType rs
  else RatchetState.consumeMessageKey F theirEk ck counter msgType rs

/-! ## 1. Callee Environment & Shared Tail `B49 → B50 → B62` -/

private def b22Callees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl bug22ConsumeMkMachCFG.symSigs [
    fun s => ∃ pa sa,
      s = abiCallSpec 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed),
    fun s => ∃ ptr size pa sa,
      s = abiCallSpec 3 0
        (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed),
    fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec,
    fun _ => False, fun _ => False,
    fun s => ∃ bufPtr theirEkPtr dqRs dqEk rcs theirEk,
      s = abiCallSpec 3 2
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs
          theirEk),
    fun _ => False,
    fun s => ∃ pa sa sretPtr keyPtr dataPtr dqKey dqData key data,
      s = abiCallSpec 5 1
        (hmacSha256Spec F (m.Heap pa sa) sretPtr keyPtr dataPtr dqKey dqData
          key data)
  ]

private theorem b22_callees_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl) (panicStack : Nat)
    (hnoVen : ∀ off, pl.veneerAt bug22ConsumeMkAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr size pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hfind : ∀ bufPtr theirEkPtr dqRs dqEk rcs theirEk,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId)
        ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs
          theirEk))
    (hhmac : ∀ pa sa sretPtr keyPtr dataPtr dqKey dqData key data,
      AbiCallOk onExit
        (pl.atomAddr
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId)
        ctx
        (hmacSha256Spec F (m.Heap pa sa) sretPtr keyPtr dataPtr dqKey dqData
          key data)) :
    VDec.Lift.CalleeAbiEnv onExit bug22ConsumeMkAtom pl ctx
      (ratchetConsumeMkStackNeed m panicStack - 480)
      bug22ConsumeMkMachCFG.symSigs (b22Callees F m)
      bug22ConsumeMkMachCFG.sretSyms := by
  have hstk : m.mallocStackNeed ≤ ratchetConsumeMkStackNeed m panicStack - 480 ∧
      m.freeStackNeed ≤ ratchetConsumeMkStackNeed m panicStack - 480 ∧
      5120 ≤ ratchetConsumeMkStackNeed m panicStack - 480 := by
    unfold ratchetConsumeMkStackNeed; simp only [Nat.max_def]
    repeat (split <;> try omega)
  exact calleeAbiEnv_ofList fun i _ h => match i with
  | 0 => by
    cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨pa, sa, hs⟩ => ⟨_, hs, {}, hstk.1, halloc pa sa⟩
  | 1 => by
    cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨ptr, size, pa, sa, hs⟩ => ⟨_, hs, {}, hstk.2.1, hdealloc ptr size pa sa⟩
  | 2 => by
    cases h; exact calleeEntryOk_abi rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ hs => ⟨_, hs, {}, by dsimp [rustNoAllocShimSpec]; omega, hshim⟩
  | 3 | 4 | 6 => by cases h; exact calleeEntryOk_data
  | 5 => by
    cases h; exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨bufPtr, theirEkPtr, dqRs, dqEk, rcs, theirEk, hs⟩ =>
        ⟨_, hs, {}, by dsimp [findReceiverChainIndexSpec]; omega,
          hfind bufPtr theirEkPtr dqRs dqEk rcs theirEk⟩
  | 7 => by
    cases h; exact calleeEntryOk_abi_atom rfl (fun r _ _ _ => hnoVen r.offset)
      fun _ ⟨pa, sa, sretPtr, keyPtr, dataPtr, dqKey, dqData, key, data, hs⟩ =>
        ⟨_, hs, {}, by dsimp [hmacSha256Spec]; omega,
          hhmac pa sa sretPtr keyPtr dataPtr dqKey dqData key data⟩

private theorem b22_hb49_cont {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (F : ShaCompress) (m : MallocngIface onExit pl)
    (panicStack : Nat)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr a3 a4 newCkBufPtr rcBufPtr : BitVec 64)
    (dqEk dqAddr : Dfrac) (rs : RatchetState) (theirEk : PublicKey)
    (ck : ChainKey) (msgType : MessageType) (addrStr rsPad ckPad : List (BitVec 8))
    (physAvail slotsAvail idx rcCap : Nat) (rc : ReceiverChain)
    (ab : AllocaId → BitVec 64)
    (hidx : rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) = some idx)
    (hidxLt : idx < rs.receiverChains.length)
    (hrc : rs.receiverChains[idx]? = some rc)
    (hab0_bd : (ab 0).toNat + 380 ≤ 2 ^ 64)
    (hsretAl : sretPtr.toNat % 8 = 0) (hsret88 : sretPtr.toNat + 0x58 ≤ 2 ^ 64)
    (hphys2 : 2 * mallocPhysCost 32 ≤ physAvail)
    (hslots2 : 2 * mallocSlotsCost 32 ≤ slotsAvail)
    (hphys_post : physAvail - ratchetConsumeMkPhysNeed rs ck ck.index ≤
      physAvail - mallocPhysCost 32 - mallocPhysCost 32)
    (hslots_post : slotsAvail - ratchetConsumeMkSlotsNeed rs ck ck.index ≤
      slotsAvail - mallocSlotsCost 32 - mallocSlotsCost 32)
    (hckBd : ckPtr.toNat + 36 ≤ 2 ^ 64)
    (hrsBd : rsPtr.toNat + 176 ≤ 2 ^ 64) (hrsPad : rsPad.length = 4)
    (hrcVecBd : rsPtr.toNat + 24 ≤ 2 ^ 64)
    (hrcLenLe : rs.receiverChains.length ≤ rcCap) (hrcCap63 : rcCap < 2 ^ 63)
    (hrc104_63 : 104 * rcCap < 2 ^ 63) (hrcBufNe : rcBufPtr ≠ 0#64)
    (hrcBufAl : rcBufPtr.toNat % 8 = 0)
    (hrcBufBd : rcBufPtr.toNat + 104 * rcCap ≤ 2 ^ 64)
    (hnewCkNe : newCkBufPtr ≠ 0#64) (hnewCkBd : newCkBufPtr.toNat + 32 ≤ 2 ^ 64)
    (hchBd : (rcBufPtr + BitVec.ofNat 64 (104 * idx)).toNat + 104 ≤ 2 ^ 64)
    (hckPad : ckPad.length = 4) :
    let chPtr := rcBufPtr + BitVec.ofNat 64 (104 * idx)
    let spec := ratchetConsumeMessageKeySpecOf (bug22ConsumeMkEval F) m.Heap
      m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk .full dqAddr rs
      theirEk ck ck.index msgType addrStr physAvail slotsAvail
      (ratchetConsumeMkPhysNeed rs ck ck.index)
      (ratchetConsumeMkSlotsNeed rs ck ck.index)
      (ratchetConsumeMkStackNeed m panicStack)
    let args := [.i64 sretPtr, .i64 rsPtr, .i64 theirEkPtr, .i64 ckPtr,
      .i64 a3, .i64 a4, .i64 addrStrPtr, .i64 (BitVec.ofNat 64 addrStr.length)]
    IRReaches bug22ConsumeMkIR (b22Callees F m) ab
      (fun rv => abiCallPostSret spec args 0 rv ∗ allocasUninit ab bug22ConsumeMkIR.allocas 0)
      49 [.i64 chPtr, .i64 (ck.index.zeroExtend 64), .i64 newCkBufPtr, .i64 ckPtr, .i64 sretPtr]
      (ptsToUninit (ab 0) 120 ∗ ptsToU32 (ab 0 + 120#64) .full ck.index ∗
        ptsToU64 (ab 0 + 124#64) .full addrStrPtr ∗
        ptsToU64 (ab 0 + 132#64) .full (BitVec.ofNat 64 addrStr.length) ∗
        ptsToUninit (ab 0 + 140#64) 4 ∗ ptsToU32 (ab 0 + 144#64) .full ck.index ∗
        ptsToU64 (ab 0 + 148#64) .full 0#64 ∗ ptsToUninit (ab 0 + 156#64) 1 ∗
        ptsToUninit (ab 0 + 157#64) 95 ∗ ptsToUninit (ab 0 + 252#64) 32 ∗
        ptsToUninit (ab 0 + 284#64) 96 ∗ ptsToUninit sretPtr 0x58 ∗
        ptsToU64 rsPtr .full (BitVec.ofNat 64 rcCap) ∗
        ptsToU64 (rsPtr + 8#64) .full rcBufPtr ∗
        ptsToU64 (rsPtr + 16#64) .full (BitVec.ofNat 64 rs.receiverChains.length) ∗
        ptsToUninit (rcBufPtr + BitVec.ofNat 64 (104 * rs.receiverChains.length))
          (104 * (rcCap - rs.receiverChains.length)) ∗
        m.Block rcBufPtr (104 * rcCap) ∗
        ProtoChainSliceOwn m.Block rcBufPtr .full
          ((rs.receiverChains.map .ofReceiverChain).take idx) ∗
        RustVecU8Own m.Block chPtr .full (ProtoChainData.ofReceiverChain rc).senderRatchetKey ∗
        RustVecU8Own m.Block (chPtr + 24#64) .full
          (ProtoChainData.ofReceiverChain rc).senderRatchetKeyPrivate ∗
        VecProtoMessageKeyOwn m.Block (chPtr + 48#64) .full
          (ProtoChainData.ofReceiverChain rc).messageKeys ∗
        ptsToUninit (chPtr + 72#64) 28 ∗ ptsTo (chPtr + 100#64) .full ckPad ∗
        ProtoChainSliceOwn m.Block (rcBufPtr + BitVec.ofNat 64 (104 * (idx + 1))) .full
          ((rs.receiverChains.map .ofReceiverChain).drop (idx + 1)) ∗
        OptSenderChainAt (rsPtr + 0x18#64) .full rs.senderChain ∗
        ptsTo (rsPtr + 0x80#64) .full (keyToBytes32 rs.rootKey) ∗
        ptsToU64 (rsPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
        ptsToU32 (rsPtr + 0xa8#64) .full rs.previousCounter ∗
        ptsTo (rsPtr + 0xac#64) .full rsPad ∗
        PublicKeyAt theirEkPtr dqEk theirEk ∗
        ptsTo ckPtr .full (keyToBytes32 ck.key) ∗
        ptsToU32 (ckPtr + 32#64) .full ck.index ∗
        ptsTo newCkBufPtr .full (keyToBytes32 ck.key) ∗ m.Block newCkBufPtr 32 ∗
        ptsTo addrStrPtr dqAddr addrStr ∗
        m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32))
      (tailPost := abiCallPostSret spec args 0) := by
  intro chPtr spec args
  have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have hrcCapNe0 : rcCap ≠ 0 := by omega
  ir_alloca_split (chPtr + 72#64), [16, 8, 4]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_blk bug22ConsumeMk_ir_49
  ir_sep_rw [show ptsToU8 (ab 0 + 156#64) .full 1#8 =
    ptsTo (ab 0 + 156#64) .full [messageKeySeed] from rfl]
  ir_call (hmacSha256Spec F
    (m.Heap (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32))
    (ab 0 + 252#64) ckPtr (ab 0 + 156#64) .full .full
    (keyToBytes32 ck.key) [messageKeySeed]) with _hm
  swap
  · exact ⟨rfl, rfl, by rw [hck32]; rfl, rfl, rfl, by bv_omega,
      by rw [hck32]; omega, by rw [hck32]; decide,
      by rw [show [messageKeySeed].length = 1 from rfl]; bv_omega, by decide⟩
  ir_steps; ir_call rustNoAllocShimSpec; ir_steps
  ir_call (rdlAllocSpec m.Heap m.Block (physAvail - mallocPhysCost 32)
    (slotsAvail - mallocSlotsCost 32) m.mallocStackNeed) with seedBufPtr
  swap
  · exact ⟨by decide, by decide, by decide, by decide,
      by rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl]; omega,
      by rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl]; omega⟩
  ir_pure_left ⟨hseedNe, _, _, hseedBd⟩
  rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl] at hseedBd ⊢
  ir_steps
  ir_branch hseedNull; · exfalso; exact hseedNe (by simpa using hseedNull)
  · have hhm32 : (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]).length = 32 :=
      hmacWith_length F (keyToBytes32 ck.key) [messageKeySeed]
    ir_alloca_split sretPtr, [4, 4, 16, 8, 4, 52]
    ir_alloca_split seedBufPtr, [16, 16]
    ir_materialize_uninit (sretPtr + 4#64), sPad4, hsPad4
    ir_materialize_uninit (sretPtr + 36#64), sTail52, hsTail52
    ir_sep_rw [ptsTo_split32_2Q (ab 0 + 252#64) .full
      (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) hhm32]
    ir_blk bug22ConsumeMk_ir_50
    ir_sep_rw [← ptsTo_split32_2Q (ab 0 + 252#64) .full
      (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) hhm32]
    ir_sep_rw [← ptsTo_split32_2Q seedBufPtr .full
      (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) hhm32]
    ir_sep_apply (demote_chainKeyAt ckPtr ck)
    rw [show BitVec.truncate 32 (ck.index.zeroExtend 64) = ck.index by bv_omega]
    let rc' : ReceiverChain := { rc with chainKey := some ck }
    set rs' : RatchetState := { rs with receiverChains := rs.receiverChains.set idx rc' }
    have hnewOptCk :
        (ptsToU64 (chPtr + 72#64) .full 32#64 ∗
          ptsToU64 (chPtr + 80#64) .full newCkBufPtr ∗
          ptsToU64 (chPtr + 88#64) .full 32#64 ∗
          ptsTo newCkBufPtr .full (keyToBytes32 ck.key) ∗ m.Block newCkBufPtr 32 ∗
          ptsToU32 (chPtr + 96#64) .full ck.index ∗
          ptsTo (chPtr + 100#64) .full ckPad) ⊢
        OptProtoChainKeyOwn m.Block (chPtr + 72#64) .full
          (ProtoChainData.ofReceiverChain rc').chainKey := by
      unfold OptProtoChainKeyOwn ProtoChainData.ofReceiverChain; dsimp only [rc']
      refine Entails.trans ?_ (sepExists_intro _ ckPad)
      refine pure_sepConj_intro_left ⟨by dsimp only [chPtr]; bv_omega, hckPad⟩ ?_
      have hv := pack_rustVecU8_tight32 m.Block (chPtr + 72#64) newCkBufPtr
        (keyToBytes32 ck.key) hck32 (by dsimp only [chPtr]; bv_omega) hnewCkNe hnewCkBd
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv ⊢
      sep_rw [hv]; sep_perm
    ir_sep_apply hnewOptCk
    have hchOwn' :
        (RustVecU8Own m.Block chPtr .full (ProtoChainData.ofReceiverChain rc).senderRatchetKey ∗
          RustVecU8Own m.Block (chPtr + 24#64) .full
            (ProtoChainData.ofReceiverChain rc).senderRatchetKeyPrivate ∗
          VecProtoMessageKeyOwn m.Block (chPtr + 48#64) .full
            (ProtoChainData.ofReceiverChain rc).messageKeys ∗
          OptProtoChainKeyOwn m.Block (chPtr + 72#64) .full
            (ProtoChainData.ofReceiverChain rc').chainKey) ⊢
        ProtoChainOwn m.Block chPtr .full (ProtoChainData.ofReceiverChain rc') := by
      unfold ProtoChainOwn; exact pure_sepConj_intro_left hchBd Entails.rfl
    ir_sep_apply hchOwn'
    have hslice' :
        (ProtoChainSliceOwn m.Block rcBufPtr .full
            ((rs.receiverChains.map .ofReceiverChain).take idx) ∗
          ProtoChainOwn m.Block chPtr .full (ProtoChainData.ofReceiverChain rc') ∗
          ProtoChainSliceOwn m.Block (rcBufPtr + BitVec.ofNat 64 (104 * (idx + 1))) .full
            ((rs.receiverChains.map .ofReceiverChain).drop (idx + 1))) =
        ProtoChainSliceOwn m.Block rcBufPtr .full
          (rs'.receiverChains.map .ofReceiverChain) := by
      rw [show rs'.receiverChains.map ProtoChainData.ofReceiverChain =
          (rs.receiverChains.map ProtoChainData.ofReceiverChain).set idx
            (ProtoChainData.ofReceiverChain rc') by dsimp only [rs']; rw [List.map_set]]
      simpa only [chPtr, AtomSep.sepConj_assoc] using
        protoChainSliceOwn_set m.Block .full (rs.receiverChains.map .ofReceiverChain)
          rcBufPtr idx (ProtoChainData.ofReceiverChain rc') (by simp [hidxLt])
    ir_sep_rw [hslice']
    have hrsLen' : rs'.receiverChains.length = rs.receiverChains.length := by
      dsimp only [rs']; simp
    have hpk := pack_ratchetState_full m.Block rsPtr rs' rsPad rcCap rcBufPtr
      hrsBd hrsPad hrcVecBd (by rw [hrsLen']; exact hrcLenLe) hrcCap63 hrc104_63
      hrcBufNe hrcBufAl hrcBufBd
    simp only [hrcCapNe0, ↓reduceIte, hrsLen'] at hpk
    ir_sep_apply hpk
    have hresOwn :
        (ptsToU32 sretPtr .full 1#32 ∗ ptsTo (sretPtr + 4#64) .full sPad4 ∗
          ptsToU64 (sretPtr + 8#64) .full 32#64 ∗
          ptsToU64 (sretPtr + 16#64) .full seedBufPtr ∗
          ptsToU64 (sretPtr + 24#64) .full 32#64 ∗
          ptsTo seedBufPtr .full (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) ∗
          m.Block seedBufPtr 32 ∗ ptsToU32 (sretPtr + 32#64) .full ck.index ∗
          ptsTo (sretPtr + 36#64) .full sTail52) ⊢
        ConsumeMessageKeyResultOwn m.Block sretPtr .full
          (.ok (MessageKeyGenVal.seed (ck.messageKeys F))) := by
      dsimp only [ConsumeMessageKeyResultOwn, MessageKeyGenValOwn]
      refine Entails.trans ?_ (sepExists_intro _ sPad4)
      refine Entails.trans ?_ (sepExists_intro _ sTail52)
      refine pure_sepConj_intro_left ⟨hsretAl, hsret88, hsPad4, hsTail52⟩ ?_
      have hv := pack_rustVecU8_tight32 m.Block (sretPtr + 8#64) seedBufPtr
        (hmacWith F (keyToBytes32 ck.key) [messageKeySeed]) hhm32
        (by bv_omega) hseedNe hseedBd
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
      sep_rw [hv]; sep_perm
    ir_sep_apply hresOwn
    ir_alloca_reclaim (ab 0), 380
    ir_blk bug22ConsumeMk_ir_62
    have heval : bug22ConsumeMkEval F theirEk ck ck.index msgType rs =
        (.ok (ck.messageKeys F), rs') := by
      unfold bug22ConsumeMkEval; simp only [↓reduceIte, hidx, hrc]; rfl
    dsimp only [abiCallPostSret, VDec.Lift.regsOfArgsSret, allocasUninit,
      bug22ConsumeMkIR, spec, ratchetConsumeMessageKeySpecOf]
    change _ ⊢ (_ ∗ (ptsToUninit (ab 0) 380 ∗ emp))
    rw [heval]
    refine Entails.trans ?_
      (sepConj_mono_left _ (sepExists_intro _ (physAvail - mallocPhysCost 32 - mallocPhysCost 32)))
    refine Entails.trans ?_
      (sepConj_mono_left _ (sepExists_intro _ (slotsAvail - mallocSlotsCost 32 - mallocSlotsCost 32)))
    refine Entails.trans ?_
      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hphys_post, hslots_post⟩ Entails.rfl))
    sep_cancel

/-! ## 2. Main `Natural/Bug22` `consume_message_key` Theorem (`0-sorry`) -/

theorem bug22_consume_message_key_eq_idx_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl) (panicStack : Nat)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64)
    (dqEk dqAddr : Dfrac) (rs : RatchetState) (theirEk : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    (addrStr : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hcounterEq : counter = ck.index)
    (hfound : ∃ idx,
      rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) =
        some idx)
    (hcode : ctx ⊢ CodeAtomLoaded bug22ConsumeMkAtom pl)
    (hnoVen : ∀ off, pl.veneerAt bug22ConsumeMkAtom.id off = none)
    (halloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed))
    (hdealloc : ∀ ptr size pa sa,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockNoRefundSpec m.Heap m.Block ptr size pa sa m.freeStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec)
    (hfind : ∀ bufPtr theirEkPtr dqRs dqEk rcs theirEk,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId)
        ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr dqRs dqEk rcs
          theirEk))
    (hhmac : ∀ pa sa sretPtr keyPtr dataPtr dqKey dqData key data,
      AbiCallOk onExit
        (pl.atomAddr
          rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256AtomId)
        ctx
        (hmacSha256Spec F (m.Heap pa sa) sretPtr keyPtr dataPtr dqKey dqData
          key data)) :
    AbiCallOk onExit (pl.atomAddr bug22ConsumeMkAtom.id) ctx
      (ratchetConsumeMessageKeySpecOf (bug22ConsumeMkEval F) m.Heap m.Block
        sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk .full dqAddr
        rs theirEk ck counter msgType addrStr physAvail slotsAvail
        (ratchetConsumeMkPhysNeed rs ck counter)
        (ratchetConsumeMkSlotsNeed rs ck counter)
        (ratchetConsumeMkStackNeed m panicStack)) := by
  subst hcounterEq
  obtain ⟨idx, hidx⟩ := hfound
  have hidxLt : idx < rs.receiverChains.length := findIdx_lt_length hidx
  have hrc : rs.receiverChains[idx]? = some (rs.receiverChains[idx]'hidxLt) :=
    List.getElem?_eq_getElem hidxLt
  set rc := rs.receiverChains[idx]'hidxLt
  set mcs := ratchetConsumeMkStackNeed m panicStack - 480
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds
    bug22ConsumeMkAtom bug22ConsumeMkMachCFG bug22ConsumeMkHints
    bug22ConsumeMkIR (b22Callees F m) _ 7 0 mcs
    hcode bug22ConsumeMk_decompiled bug22ConsumeMk_all64 rfl rfl rfl
    (hstack := by
      dsimp only [mcs, ratchetConsumeMessageKeySpecOf, bug22ConsumeMkHints]
      unfold ratchetConsumeMkStackNeed; simp only [Nat.max_def]
      repeat (split <;> try omega))
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (b22_callees_ok F m panicStack hnoVen halloc hdealloc hshim hfind hhmac)
    ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero
      _ _ (by decide))
  refine irFnOkWith_abiSret7 fun ab sret a0 a1 a2 a3 a4 a5 a6 hab => ?_
  have hab0_bd : (ab 0).toNat + 380 ≤ 2 ^ 64 :=
    Nat.le_trans (hab 0 380 (by simp [bug22ConsumeMkIR])).2 (by decide)
  rw [show allocasUninit ab bug22ConsumeMkIR.allocas 0 =
    ptsToUninit (ab 0) 380 ∗ emp from rfl]
  dsimp only [ratchetConsumeMessageKeySpecOf]
  ir_pure_left ⟨hsret, ha0, ha1, ha2, ha3, ha4, ha5, ha6, hsretAl, hsret88,
    haddr63, haddrBd, hphys, hslots⟩
  subst sret a0 a1 a2 a5 a6
  have hneedP : 2 * mallocPhysCost 32 ≤ ratchetConsumeMkPhysNeed rs ck ck.index := by
    unfold ratchetConsumeMkPhysNeed
    simp only [BitVec.lt_def, Nat.lt_irrefl, ↓reduceIte, BitVec.sub_self,
      BitVec.toNat_zero, Nat.not_lt_zero]; omega
  have hneedS : 2 * mallocSlotsCost 32 ≤ ratchetConsumeMkSlotsNeed rs ck ck.index := by
    unfold ratchetConsumeMkSlotsNeed
    simp only [BitVec.lt_def, Nat.lt_irrefl, ↓reduceIte, BitVec.sub_self,
      BitVec.toNat_zero, Nat.not_lt_zero]; omega
  have hphys2 : 2 * mallocPhysCost 32 ≤ physAvail := by omega
  have hslots2 : 2 * mallocSlotsCost 32 ≤ slotsAvail := by omega
  have hphys_post : physAvail - ratchetConsumeMkPhysNeed rs ck ck.index ≤
      physAvail - mallocPhysCost 32 - mallocPhysCost 32 := by omega
  have hslots_post : slotsAvail - ratchetConsumeMkSlotsNeed rs ck ck.index ≤
      slotsAvail - mallocSlotsCost 32 - mallocSlotsCost 32 := by omega
  ir_open_inv chainKeyAt_open ckPtr .full ck as [hckBd]
  ir_open_inv ratchetStateOwn_open m.Block rsPtr .full rs as [rsPad, hrsBd, hrsPad]
  ir_alloca_split (ab 0), [120, 4, 16, 4, 4, 8, 1, 95, 32, 96]
  ir_blk bug22ConsumeMk_ir_0; rw [ha3]
  have hcs0 : (AtomSep.subPState ck.index ck.index).c = true := by
    rw [VDec.IR.subPState_c_eq_decide]; simp
  ir_branch hb0; swap; · exfalso; rw [hcs0] at hb0; cases hb0
  · ir_blk bug22ConsumeMk_ir_11
    rw [show (ck.index - ck.index).zeroExtend 64 = 0#64 by rw [BitVec.sub_self]; rfl]
    have hcs11 : (AtomSep.subPState (BitVec.ofNat 64 rs.maxForwardJumps) 0#64).c = true := by
      rw [VDec.IR.subPState_c_eq_decide, show (0#64 : BitVec 64).toNat = 0 from rfl]; simp
    ir_branch hb11; swap; · exfalso; rw [hcs11] at hb11; cases hb11
    · ir_blk bug22ConsumeMk_ir_16
      ir_branch hb16; swap; · exfalso; revert hb16; decide
      · ir_blk bug22ConsumeMk_ir_19
        rw [show BitVec.truncate 32 (ck.index.zeroExtend 64) = ck.index by bv_omega]
        ir_branch hb19; swap; · exfalso; rw [hcs0] at hb19; cases hb19
        · ir_open_inv vecProtoChainOwn_full_open m.Block rsPtr
            (rs.receiverChains.map .ofReceiverChain)
            as [rcCap, rcBufPtr, hrcVecBd, hrcLenLe, hrcCap63, hrc104_63,
                hrcBufNe, hrcBufAl, hrcBufBd]
          have hrcLenMap : (rs.receiverChains.map ProtoChainData.ofReceiverChain).length =
              rs.receiverChains.length := List.length_map _
          rw [hrcLenMap] at hrcLenLe
          have hrcCapNe0 : rcCap ≠ 0 := by omega
          simp only [hrcCapNe0, ↓reduceIte, hrcLenMap]
          ir_blk bug22ConsumeMk_ir_42; ir_blk bug22ConsumeMk_ir_44
          ir_call (findReceiverChainIndexSpec m.Block rcBufPtr theirEkPtr .full
            dqEk rs.receiverChains theirEk) with foundTag foundIdx
          swap; · exact ⟨rfl, rfl, rfl, by omega, Or.inr (by omega)⟩
          ir_pure_left hfindRet; rw [hidx] at hfindRet
          obtain ⟨hft, hfi⟩ := hfindRet; subst hft hfi
          ir_steps; ir_branch hnotFound; · exfalso; revert hnotFound; decide
          · ir_blk bug22ConsumeMk_ir_45
            ir_call rustNoAllocShimSpec; ir_steps
            ir_call (rdlAllocSpec m.Heap m.Block physAvail slotsAvail
              m.mallocStackNeed) with newCkBufPtr
            swap
            · exact ⟨by decide, by decide, by decide, by decide,
                by rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl]; omega,
                by rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl]; omega⟩
            ir_pure_left ⟨hnewCkNe, _, _, hnewCkBd⟩
            rw [show (BitVec.zeroExtend 64 32#32).toNat = 32 from rfl] at hnewCkBd ⊢
            ir_steps; ir_branch hnewCkNull; · exfalso; exact hnewCkNe (by simpa using hnewCkNull)
            · have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
              ir_alloca_split newCkBufPtr, [16, 16]
              ir_sep_rw [ptsTo_split32_2Q ckPtr .full (keyToBytes32 ck.key) hck32]
              ir_blk bug22ConsumeMk_ir_46
              have hidxLtBv := subPState_c_lt_ofNat64 hidxLt (by omega)
              ir_branch hoob46; · exfalso; rw [hidxLtBv] at hoob46; cases hoob46
              · ir_sep_rw [← ptsTo_split32_2Q ckPtr .full (keyToBytes32 ck.key) hck32]
                ir_sep_rw [← ptsTo_split32_2Q newCkBufPtr .full (keyToBytes32 ck.key) hck32]
                have hmapIdx : (rs.receiverChains.map ProtoChainData.ofReceiverChain)[idx]? =
                    some (ProtoChainData.ofReceiverChain rc) := by
                  rw [List.getElem?_map, hrc]; rfl
                ir_sep_rw [protoChainSliceOwn_split m.Block .full
                  (rs.receiverChains.map .ofReceiverChain) rcBufPtr idx
                  (ProtoChainData.ofReceiverChain rc) hmapIdx]
                set chPtr := rcBufPtr + BitVec.ofNat 64 (104 * idx)
                have hchAddr : rcBufPtr + BitVec.ofNat 64 idx *
                    BitVec.zeroExtend 64 104#32 = chPtr := by
                  rw [show (BitVec.zeroExtend 64 104#32 : BitVec 64) = 104#64 from rfl,
                    ← BitVec.ofNat_mul, Nat.mul_comm]
                ir_open_inv protoChainOwn_open m.Block chPtr .full
                  (ProtoChainData.ofReceiverChain rc) as [hchBd]
                have hcont := fun ckPad hckPad =>
                  b22_hb49_cont F m panicStack sretPtr rsPtr theirEkPtr
                    ckPtr addrStrPtr a3 a4 newCkBufPtr rcBufPtr dqEk dqAddr rs theirEk
                    ck msgType addrStr rsPad ckPad physAvail slotsAvail idx rcCap rc ab
                    hidx hidxLt hrc hab0_bd hsretAl hsret88 hphys2 hslots2
                    hphys_post hslots_post hckBd hrsBd hrsPad hrcVecBd hrcLenLe
                    hrcCap63 hrc104_63 hrcBufNe hrcBufAl hrcBufBd hnewCkNe
                    hnewCkBd hchBd hckPad
                cases hckOld : (ProtoChainData.ofReceiverChain rc).chainKey with
                | none =>
                  ir_open_inv optProtoChainKeyOwn_none_open m.Block (chPtr + 72#64) .full
                    as [oldTail, _hOldBd, hOldLen]
                  ir_enter; ir_steps; rw [hchAddr]; ir_steps
                  ir_branch hlt47; swap; · exfalso; revert hlt47; decide
                  · have htailSplit := ptsTo_split_at (chPtr + 80#64) .full oldTail 20
                      (by omega) (by omega)
                    simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at htailSplit ⊢
                    ir_sep_rw [htailSplit]; ir_alloca_reclaim (chPtr + 72#64), 28
                    exact IRReaches.conseq (by sep_cancel) (hcont (oldTail.drop 20) (by simp [hOldLen]))
                | some oldCk =>
                  ir_open_inv optProtoChainKeyOwn_some_open m.Block (chPtr + 72#64) .full oldCk
                    as [oldPad, _hOldBd, hOldPad]
                  ir_open_inv rustVecU8Own_full_open m.Block (chPtr + 72#64) oldCk.key
                    as [oldCap, oldBufPtr, _hOldV, hOldLe, hOldCap63, hOldNe, _hOldBufBd]
                  ir_enter; ir_steps; rw [hchAddr]; ir_steps
                  by_cases hcap0 : oldCap = 0
                  · subst hcap0; simp only [↓reduceIte]
                    ir_branch hlt47; swap; · exfalso; revert hlt47; decide
                    · ir_alloca_reclaim (chPtr + 72#64), 28
                      rw [show chPtr + OfNat.ofNat 72 + OfNat.ofNat 28 = chPtr + 100#64 by bv_omega]
                      exact IRReaches.conseq (by sep_cancel) (hcont oldPad hOldPad)
                  · simp only [hcap0, ↓reduceIte]
                    have hsltF : ((AtomSep.subPState (BitVec.ofNat 64 oldCap) 1#64).n !=
                        (AtomSep.subPState (BitVec.ofNat 64 oldCap) 1#64).v) = false := by
                      change Arm64.ConditionHolds .LT
                        (AtomSep.subPState (BitVec.ofNat 64 oldCap) 1#64) = false
                      rw [AtomSep.conditionHolds_LT_subPState]
                      cases h : BitVec.slt (BitVec.ofNat 64 oldCap) 1#64 with
                      | false => rfl
                      | true => exfalso; exact hcap0 ((slt_one_eq_true_iff hOldCap63).mp h)
                    ir_branch hlt47; · exfalso; rw [hsltF] at hlt47; cases hlt47
                    · ir_blk bug22ConsumeMk_ir_48
                      ir_sep_apply (show (ptsTo oldBufPtr .full oldCk.key ∗
                          ptsToUninit (oldBufPtr + BitVec.ofNat 64 oldCk.key.length)
                            (oldCap - oldCk.key.length)) ⊢ |==> ptsToUninit oldBufPtr oldCap by
                        refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ _))
                          (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
                        rw [← ptsToUninit_add (by omega), Nat.add_sub_cancel' hOldLe]; exact Entails.rfl)
                      ir_call (freeBlockNoRefundSpec m.Heap m.Block oldBufPtr
                        oldCap (physAvail - mallocPhysCost 32)
                        (slotsAvail - mallocSlotsCost 32) m.freeStackNeed)
                      ir_steps; ir_alloca_reclaim (chPtr + 72#64), 28
                      rw [show chPtr + OfNat.ofNat 72 + OfNat.ofNat 28 = chPtr + 100#64 by bv_omega]
                      exact IRReaches.conseq (by sep_cancel) (hcont oldPad hOldPad)

end BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk
