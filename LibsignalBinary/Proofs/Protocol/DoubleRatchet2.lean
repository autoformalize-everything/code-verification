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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2h -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.RatchetKeys1a
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2b
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2h2
import LibsignalBinary.Proofs.ConsumeMessageKey.ModelProofs.AdvanceAndFrame

/-!
# `RatchetState::consume_message_key` Top-Level Contracts (`Protocol.DoubleRatchet2`)

Defines `ratchetConsumeMessageKeyAbortSpec` (`rfl`-identical to
`Cli.ExtDepsProtocol3.ratchetConsumeMessageKeySpec`) and proves entry dispatch (`+0x000 .. +0x35c`)
plus `0-sorry` `AbiCallOk` contracts (`ratchet_consume_message_key_abort_at_atom_ok`,
`ratchet_consume_message_key_abort_atom_ok`, `ratchet_consume_message_key_abort_sym_ok`,
`ratchet_consume_message_key_atom_ok`, `ratchet_consume_message_key_sym_ok`, and
`ratchet_consume_message_key_valid_sym_ok`) for `P109` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DoubleRatchet2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add
  sepExists_intro sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left emp_sepConj
  sepConj_emp sepConj_mono_left sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.MuslRust (memmoveInBufSpec memmoveInBufSpec_frameX16 memmoveInBufSpec_frameX30
  memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30)
open VerifiedLibraries.RustStd (divergeSpec divergeSpec_frameX16 divergeSpec_frameX30)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress PublicKey ChainKey ReceiverChain RatchetState
  MessageType SignalProtocolError maxMessageKeys)
open CryptoVerification.SessionModel (ChainsOk chainStepN skippedKeys)
open CryptoVerification.SessionModel.AdvanceAndFrame (step1 mem_of_getElem?_some chainStepN_index_eq
  index_toNat_add_sub_eq findReceiverChainIndex_set_thm getElem?_set_eq_of_some set_set_eq
  consumeMessageKey_advance_thm consumeMessageKey_panic_iff_thm)
open LibsignalBinary.Proofs.Runtime.Defs (panicWithHookSym optionExpectFailedSym panicConstAddSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PANIC_HOOK_HEAP_PHYS PANIC_HOOK_HEAP_SLOTS)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx
  ProtocolCoreCtx ProtocolCryptoCtx ProtocolSessionCoreCtx
  ProtocolMergedRoCtx maxLogLevelFilterSym subtleBlackBoxDalekSym)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolConsumeMkCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (messageTypeByte PublicKeyAt ChainKeyAt
  OptSenderChainAt VecProtoChainOwn RatchetStateOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.CoreCurve (subtleBlackBoxU8Spec)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmacSha256Atom hmacSha256Spec
  hmacSha256Spec_frameX16 hmacSha256Spec_frameX30 hmac_sha256_atom_ok)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (MessageKeyGenVal)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp reaches_pure_4th
  reaches_forget_ptsTo reaches_merge_uninit ofNat64_toNat memcpy_in_rt simdCsEq_refl simdCsEq_v8_15)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (reaches_bind_framed)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (findRecvChainIdxAtom
  ratchetConsumeMessageKeyAtom ratchetConsumeMessageKeySym ConsumeMessageKeyResultOwn
  findReceiverChainIndexSpec findReceiverChainIndexSpec_frameX16
  findReceiverChainIndexSpec_frameX30 intro_ro_atom find_receiver_chain_index_atom_ok
  findIdx_lt_length)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (ratchetConsumeMessageKeySpec
  ratchetConsumeMessageKeySpec_frameX16 ratchetConsumeMessageKeySpec_frameX30 growCredits
  ratchetConsumeMkPhysNeed ratchetConsumeMkSlotsNeed ratchetConsumeMkPhysNeed_le_max
  ratchetConsumeMkSlotsNeed_le_max ratchetConsumeMkStackNeed ConsumeSavedRegs)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2b (IsVDecErrBranch
  ratchet_consume_message_key_vdec_err_ok)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2h (reallocPhysCost_20000_eq reallocSlotsCost_20000_eq
  optionExpectAtSpec optionExpectAt_of_hook StepIterRegs)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (panicConstAtSpec panicConstAddAt_of_hook
  advance_chain_loop_at_360)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2h2 (consume_post_loop_at_50c reach_344_from_288
  split_entry_frame_480 split_288_stack merge_96_to_160)
open LibsignalBinary.Generated.Protocol (cst16_off170Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom)

export LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (
  ratchetConsumeMessageKeySpec ratchetConsumeMessageKeySpec_frameX16
  ratchetConsumeMessageKeySpec_frameX30 growCredits
)
export LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (
  ratchetConsumeMkPhysNeed ratchetConsumeMkSlotsNeed
  ratchetConsumeMkPhysNeed_le_max ratchetConsumeMkSlotsNeed_le_max ratchetConsumeMkStackNeed
)

attribute [local simp]
  hmacSha256Spec_frameX16 hmacSha256Spec_frameX30
  findReceiverChainIndexSpec_frameX16 findReceiverChainIndexSpec_frameX30
  memmoveInBufSpec_frameX16 memmoveInBufSpec_frameX30
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  divergeSpec_frameX16 divergeSpec_frameX30

private theorem ph_phys_le_2mp32 : PANIC_HOOK_HEAP_PHYS ≤ 2 * mallocPhysCost 32 := by decide
private theorem ph_slots_le_2ms32 : PANIC_HOOK_HEAP_SLOTS ≤ 2 * mallocSlotsCost 32 := by decide

attribute [local irreducible]
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost growCredits

/-! ## 1. `abortPre`-Aware `AbiSpec` (`rfl`-Identical to `Cli.ExtDepsProtocol3`) & Stack Splits -/

/-- `RatchetState::consume_message_key(rs @ x0, theirEk @ x1, ck @ x2, counter @ w3,
msgType @ w4, addr @ x5/x6, sret @ x8 : 88 B)` with `abortPre` (`rfl`-identical to `Cli.ExtDepsProtocol3`). -/
@[expose] def ratchetConsumeMessageKeyAbortSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (abortPre : SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32)
    (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = rsPtr ∧ rb.x1 = theirEkPtr ∧ rb.x2 = ckPtr ∧
      rb.x3.truncate 32 = counter ∧ rb.x4.truncate 8 = messageTypeByte msgType ∧
      rb.x5 = addrStrPtr ∧ rb.x6 = BitVec.ofNat 64 addrStr.length ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      addrStr.length < 2 ^ 63 ∧ addrStrPtr.toNat + addrStr.length ≤ 2 ^ 64 ∧
      dqCk = .full ∧ ChainsOk rs ∧ rs.maxForwardJumps < 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x58 ∗ RatchetStateOwn block rsPtr .full rs ∗
    PublicKeyAt theirEkPtr dqEk theirEk ∗ ChainKeyAt ckPtr dqCk ck ∗
    ptsTo addrStrPtr dqAddr addrStr ∗ heap physAvail slotsAvail ∗
    (if (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic then
       abortPre else emp)
  post := fun _ _ =>
    let (res, rs') := RatchetState.consumeMessageKey F theirEk ck counter msgType rs
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ConsumeMessageKeyResultOwn block sretPtr .full (res.map MessageKeyGenVal.seed) ∗
      RatchetStateOwn block rsPtr .full rs' ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
      ptsToUninit ckPtr 36 ∗ ptsTo addrStrPtr dqAddr addrStr ∗ heap pa sa

#derive_abi_frames ratchetConsumeMessageKeyAbortSpec

/-! ## 2. Parametric `+0x360` Loop Contract & Top-Level `AbiCallOk` Contracts (`P109`) -/

/-- Specification of the `+0x360 .. +0x50c` `advance_chain` loop segment, parameterized so both
the worst-case (`advance_chain_loop_at_360`) and pooled (`pooled_advance_chain_loop_at_360`)
contracts share the `+0x000 .. +0x360` entry and `+0x50c` post-loop proof. -/
abbrev AdvanceChainLoop360Ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl) (F : ShaCompress) (abortPre : SepProp)
    (rb0 rL : MachineRegs) (spF rsPtr theirEkPtr ckPtr : BitVec 64)
    (dqEk : Dfrac) (rs : RatchetState) (theirEk : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    (physAvail slotsAvail physNeed slotsNeed stackRem : Nat)
    (Frame : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  (∀ (ci : Nat) (ch0 : ReceiverChain) (r50c : MachineRegs) (pa1 sa1 : Nat),
    rs.findReceiverChainIndex theirEk = some ci → rs.receiverChains[ci]? = some ch0 →
    StepIterRegs rb0 spF rsPtr theirEkPtr ckPtr counter r50c →
    2 * mallocPhysCost 32 ≤ pa1 → 2 * mallocSlotsCost 32 ≤ sa1 →
    physAvail - physNeed ≤ pa1 - 2 * mallocPhysCost 32 →
    slotsAvail - slotsNeed ≤ sa1 - 2 * mallocSlotsCost 32 →
    Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x50c#64)
      (ctx ∗ regsOwn r50c ∗ StackBelow spF stackRem ∗
        ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
        ptsToU32 (spF + 124#64) .full counter ∗
        ptsToUninit (spF + 160#64) 32 ∗ ptsToUninit (spF + 256#64) 32 ∗
        RatchetStateOwn m.Block rsPtr .full
          { rs with
            receiverChains := rs.receiverChains.set ci
              { ch0 with
                messageKeys :=
                  (skippedKeys F (counter - ck.index).toNat ck ++ ch0.messageKeys).take maxMessageKeys } } ∗
        PublicKeyAt theirEkPtr dqEk theirEk ∗
        ChainKeyAt ckPtr .full (chainStepN F (counter - ck.index).toNat ck) ∗
        m.Heap pa1 sa1 ∗
        (if (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic then
           abortPre else emp) ∗ Frame) post) →
  Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x360#64)
    (ctx ∗ regsOwn rL ∗ StackBelow spF stackRem ∗
      ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
      ptsToU32 (spF + 124#64) .full counter ∗
      ptsToUninit (spF + 160#64) 32 ∗ ptsToUninit (spF + 256#64) 32 ∗
      RatchetStateOwn m.Block rsPtr .full rs ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
      ChainKeyAt ckPtr .full ck ∗ m.Heap physAvail slotsAvail ∗
      (if (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic then
         abortPre else emp) ∗ Frame) post

/-- Converts an `abortPre := emp` `ratchetConsumeMessageKeyAbortSpec` contract into
`ratchetConsumeMessageKeySpec` given `dqCk = .full`, `ChainsOk rs`, and `rs.maxForwardJumps < 2^64`. -/
theorem ratchet_consume_message_key_spec_of_abort {onExit : ProcessOutcome → Prop}
    {target : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {F : ShaCompress} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64} {dqEk dqCk dqAddr : Dfrac}
    {rs : RatchetState} {theirEk : PublicKey} {ck : ChainKey}
    {counter : BitVec 32} {msgType : MessageType} {addrStr : List (BitVec 8)}
    {physAvail slotsAvail physNeed slotsNeed stackNeed : Nat}
    (hdqCk : dqCk = .full) (hchains : ChainsOk rs) (hmaxJumps : rs.maxForwardJumps < 2 ^ 64)
    (h : AbiCallOk onExit target ctx
      (ratchetConsumeMessageKeyAbortSpec F heap block emp sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
        dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
        physAvail slotsAvail physNeed slotsNeed stackNeed)) :
    AbiCallOk onExit target ctx
      (ratchetConsumeMessageKeySpec F heap block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
        dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq
    (spec := ratchetConsumeMessageKeyAbortSpec F heap block emp sretPtr rsPtr theirEkPtr ckPtr
      addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
      physAvail slotsAvail physNeed slotsNeed stackNeed)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => Entails.rfl) h
  dsimp only [ratchetConsumeMessageKeySpec, ratchetConsumeMessageKeyAbortSpec]
  simp only [ite_self, sepConj_emp]
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ => ?_
  exact pure_sepConj_intro_left
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hdqCk, hchains, hmaxJumps, h13, h14⟩ Entails.rfl

/-- Generic atom-level contract for `RatchetState::consume_message_key` (`P109`) parameterized by
the `+0x360 .. +0x50c` `advance_chain` loop segment (`hloop_360`), shared between the worst-case
budget (`ratchet_consume_message_key_abort_at_atom_ok`) and the pooled `64 MiB` budget
(`PoolAllocRatchet`). -/
theorem ratchet_consume_message_key_abort_at_gen_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress) (abortPre : SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32)
    (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed panicStack stackNeed : Nat)
    (hphys_nl : ¬(ck.index < counter ∧ (counter - ck.index).toNat ≤ rs.maxForwardJumps) →
      ratchetConsumeMkPhysNeed rs ck counter ≤ physNeed)
    (hslots_nl : ¬(ck.index < counter ∧ (counter - ck.index).toNat ≤ rs.maxForwardJumps) →
      ratchetConsumeMkSlotsNeed rs ck counter ≤ slotsNeed)
    (hstack : ratchetConsumeMkStackNeed m panicStack ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hcmk : ctx ⊢ ProtocolConsumeMkCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmove : ∀ base bufBs dstOff srcOff,
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hexpect_post : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      ∀ paP saP, PANIC_HOOK_HEAP_PHYS ≤ paP → PANIC_HOOK_HEAP_SLOTS ≤ saP →
        AbiCallOk onExit (pl.symAddr optionExpectFailedSym) ctx
          (optionExpectAtSpec m.Heap (240 + panicStack)
            (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.id) 52
            (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom.id) paP saP abortPre))
    (hadd_ovf : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      AbiCallOk onExit (pl.symAddr panicConstAddSym) ctx
        (panicConstAtSpec (208 + panicStack)
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom.id) abortPre))
    (hloop_360 : ∀ rb0 r360 Frame post,
      let spF := rb0.sp - 480#64
      let stackRem := Nat.max 5120
        (Nat.max (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))
          (Nat.max m.freeStackNeed (240 + panicStack)))
      ck.index < counter → (counter - ck.index).toNat ≤ rs.maxForwardJumps →
      ChainsOk rs → physNeed ≤ physAvail → slotsNeed ≤ slotsAvail →
      spF.toNat % 16 = 0 → spF.toNat + 384 ≤ 2 ^ 64 →
      StepIterRegs rb0 spF rsPtr theirEkPtr ckPtr ck.index r360 →
      AdvanceChainLoop360Ok ctx m F abortPre rb0 r360 spF rsPtr theirEkPtr ckPtr dqEk
        rs theirEk ck counter msgType physAvail slotsAvail physNeed slotsNeed stackRem Frame post)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id) ctx
      (ratchetConsumeMessageKeyAbortSpec F m.Heap m.Block abortPre sretPtr rsPtr theirEkPtr
        ckPtr addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  by_cases herr : IsVDecErrBranch rs theirEk ck counter
  · have hnl : ¬(ck.index < counter ∧ (counter - ck.index).toNat ≤ rs.maxForwardJumps) := by
      rintro ⟨hlt_c, hle_j⟩
      rcases herr with ⟨_, hlt_j⟩ | hlt_c2
      · omega
      · exact BitVec.not_lt.mpr (BitVec.le_of_lt hlt_c) hlt_c2
    have hnp : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 ≠ .error .panic := by
      intro hp
      have ⟨hle, hj, _⟩ := (consumeMessageKey_panic_iff_thm F rs theirEk ck counter msgType).mp hp
      rcases herr with ⟨_, hlt_j⟩ | hlt_c
      · exact Nat.not_lt.mpr hj hlt_j
      · exact BitVec.not_lt.mpr hle hlt_c
    refine AbiCallOk.def_iff.mpr fun rb cap hsp hle => ?_
    dsimp only [ratchetConsumeMessageKeyAbortSpec]
    simp only [hnp, ↓reduceIte, sepConj_emp]
    refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hx2, hw3, hw4, hx5, hx6,
      hsret_al, hsret_bnd, haddr63, haddrBnd, hdqCk, hchains, hmaxJumps, hpn_le, hsln_le⟩ => ?_
    subst hdqCk
    have hv := AbiCallOk.def_iff.mp
      (ratchet_consume_message_key_vdec_err_ok m F sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
        dqEk dqAddr rs theirEk ck counter msgType addrStr physAvail slotsAvail physNeed slotsNeed
        panicStack stackNeed herr hchains hmaxJumps (hphys_nl hnl) (hslots_nl hnl) hstack hpl
        hcore hfind hcmk hro hrt hm hlog hbb hmemmove hlog_align hlog_bnd) rb cap hsp hle
    dsimp only [ratchetConsumeMessageKeySpec] at hv
    refine Reaches.conseq ?_ (fun _ => Entails.rfl) hv
    rw [pure_eq_emp ⟨hx8, hx0, hx1, hx2, hw3, hw4, hx5, hx6, hsret_al, hsret_bnd,
      haddr63, haddrBnd, hpn_le, hsln_le⟩, emp_sepConj]
    sep_frame
  set stackRem := Nat.max 5120
    (Nat.max (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))
      (Nat.max m.freeStackNeed (240 + panicStack)))
  refine AbiCallOk.conseq
    (spec := ratchetConsumeMessageKeyAbortSpec F m.Heap m.Block abortPre sretPtr rsPtr theirEkPtr
      ckPtr addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
      physAvail slotsAvail physNeed slotsNeed (480 + stackRem))
    hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl :=
    Entails.trans hcmk (by unfold ProtocolConsumeMkCtx; sep_cancel)
  have hro170 : ctx ⊢ RODataAtomLoaded cst16_off170Atom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  have hhmac := fun paH saH outPtr keyPtr dataPtr dqK dqD key data =>
    hmac_sha256_atom_ok F (m.Heap paH saH) outPtr keyPtr dataPtr dqK dqD key data
      hcrypto hpl.no_veneers (hextCrypto.sha256_compress_ok paH saH) hmemcpy hmemset
  have hfindIdx := fun bufPtr dqRs rcs =>
    find_receiver_chain_index_atom_ok m.Block bufPtr theirEkPtr dqRs dqEk rcs theirEk
      hpl hcore hfind hro hlog hbb hlog_align hlog_bnd
  have hst_hmac : 5120 ≤ stackRem := Nat.le_max_left _ _
  have hst_r1 : Nat.max (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))
      (Nat.max m.freeStackNeed (240 + panicStack)) ≤ stackRem := Nat.le_max_right _ _
  have hst_r2 : Nat.max m.freeStackNeed (240 + panicStack) ≤ stackRem :=
    Nat.le_trans (Nat.le_max_right _ _) hst_r1
  have hst_free : m.freeStackNeed ≤ stackRem := Nat.le_trans (Nat.le_max_left _ _) hst_r2
  have hst_panic : 240 + panicStack ≤ stackRem := Nat.le_trans (Nat.le_max_right _ _) hst_r2
  have hst_alloc : m.mallocStackNeed ≤ stackRem :=
    Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_add_left _ 112) (Nat.le_trans (Nat.le_max_left _ _) hst_r1))
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0_al
  dsimp only [ratchetConsumeMessageKeyAbortSpec]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hx2, hw3, hw4, hx5, hx6,
    hsret_al, hsret_bnd, _haddr63, _haddrBnd, hdqCk, hchains, hmaxJumps, hpn_le, hsln_le⟩ => ?_
  subst hdqCk
  have hr0 : rb0 = { rb0 with
      x8 := sretPtr, x0 := rsPtr, x1 := theirEkPtr, x2 := ckPtr,
      x5 := addrStrPtr, x6 := BitVec.ofNat 64 addrStr.length } := by
    cases rb0; dsimp only at *; rw [hx8, hx0, hx1, hx2, hx5, hx6]
  conv => enter [3]; conv in ChainKeyAt _ _ _ => unfold ChainKeyAt
  sym_open_inv as ⟨hckBnd⟩
  have hkey32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  sym_stack_alloc 480
  have hsp_bound : 480 ≤ rb0.sp.toNat := ‹480 ≤ rb0.sp.toNat›
  have hsp_lt := rb0.sp.isLt
  simp only [Nat.add_sub_cancel_left]
  conv in regsOwn rb0 => rw [hr0]
  sym_steps to 0x004
  set spF := rb0.sp - 480#64
  have hsp_tn : spF.toNat = rb0.sp.toNat - 480 := by dsimp only [spF]; bv_omega
  have hf_bnd : spF.toNat + 480 ≤ 2 ^ 64 := by omega
  have hsp_al : spF.toNat % 16 = 0 := by omega
  sep_rw [Entails.of_eq (split_entry_frame_480 spF)]
  sym_steps to 0x048
  rw [hw3]
  have hpack_saved :
      (ptsTo (spF + 0x180#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (spF + 0x190#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
        ptsTo (spF + 0x1a0#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo (spF + 0x1b0#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (spF + 0x1c0#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (spF + 0x1d0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
      ConsumeSavedRegs spF rb0 := Entails.rfl
  sep_rw [hpack_saved]
  sym_branch hhs_ctr
  · have hle : ck.index ≤ counter := by
      simp only [decide_eq_true_eq] at hhs_ctr; bv_omega
    conv => enter [3]; conv in RatchetStateOwn _ _ _ _ => unfold RatchetStateOwn
    sym_open_inv as ⟨padRs, hrs176, hpadRs⟩
    sym_steps to 0x18c
    have hrepack_rs0 :
        (VecProtoChainOwn m.Block rsPtr .full (rs.receiverChains.map .ofReceiverChain) ∗
          OptSenderChainAt (rsPtr + 0x18#64) .full rs.senderChain ∗
          ptsTo (rsPtr + 0x80#64) .full (keyToBytes32 rs.rootKey) ∗
          ptsToU64 (rsPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
          ptsToU32 (rsPtr + 0xa8#64) .full rs.previousCounter ∗
          ptsTo (rsPtr + 0xac#64) .full padRs) ⊢
        RatchetStateOwn m.Block rsPtr .full rs := by
      unfold RatchetStateOwn
      refine Entails.trans ?_ (sepExists_intro _ padRs)
      rw [pure_eq_emp ⟨hrs176, hpadRs⟩, emp_sepConj]; exact Entails.rfl
    sep_rw [hrepack_rs0]
    sym_branch hhs_jmp
    · have hjump_le : (counter - ck.index).toNat ≤ rs.maxForwardJumps := by
        simp only [decide_eq_true_eq, BitVec.le_def, ofNat64_toNat hmaxJumps] at hhs_jmp
        have hz : (BitVec.zeroExtend 64 (counter - ck.index)).toNat = (counter - ck.index).toNat := by bv_omega
        rwa [hz] at hhs_jmp
      have hpack_ck :
          (ptsTo ckPtr .full (keyToBytes32 ck.key) ∗ ptsToU32 (ckPtr + 32#64) .full ck.index) ⊢
          ChainKeyAt ckPtr .full ck :=
        pure_sepConj_intro_left hckBnd Entails.rfl
      sep_rw [hpack_ck]
      refine reaches_forget_ptsTo (spF + 128#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo (spF + 148#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
      refine reaches_forget_ptsTo (spF + 152#64) 8 (by sep_frame; exact Entails.rfl) (by simp) ?_
      sep_rw [Entails.of_eq (split_288_stack spF)]
      sym_bind_regs r288
      have hw20_288 : r288.x20.truncate 32 = counter := by dsimp only [r288]; simp
      have hw28_288 : r288.x28.truncate 32 = ck.index := by dsimp only [r288]; simp
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (reach_344_from_288 rb0 r288 spF ckPtr hcode hlog rfl rfl rfl (simdCsEq_refl rb0)) ?_
      sym_open_inv as ⟨r344, h3_sp, h3_fp, h3_21, h3_22, h3_23, h3_26, h3_27, h3_20, h3_28, hs344⟩
      have hx27_3 : r344.x27 = spF + 256#64 := by rw [h3_27]; dsimp only [r288]; bv_omega
      have hw20_3 : r344.x20.truncate 32 = counter := by rw [h3_20]; exact hw20_288
      have hw28_3 : r344.x28.truncate 32 = ck.index := by rw [h3_28]; exact hw28_288
      have hr3 : r344 = { r344 with
          sp := spF, x29 := spF + 384#64, x21 := ckPtr,
          x22 := sretPtr, x23 := rsPtr, x26 := theirEkPtr, x27 := spF + 256#64 } := by
        cases r344; dsimp only at *; rw [h3_sp, h3_fp, h3_21, h3_22, h3_23, h3_26, hx27_3]
      rw [hr3]
      clear h3_sp h3_fp h3_21 h3_22 h3_23 h3_26 h3_27 h3_20 h3_28 hx27_3 hw20_288 hw28_288 hr3 r288
      have hpost_lift : ∀ pa1 sa1,
          physAvail - physNeed ≤ pa1 - 2 * mallocPhysCost 32 →
          slotsAvail - slotsNeed ≤ sa1 - 2 * mallocSlotsCost 32 →
          let ret := RatchetState.consumeMessageKey F theirEk ck counter msgType rs
          (ConsumeMessageKeyResultOwn m.Block sretPtr .full (ret.1.map MessageKeyGenVal.seed) ∗
            RatchetStateOwn m.Block rsPtr .full ret.2 ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
            ptsToUninit ckPtr 36 ∗
            m.Heap (pa1 - 2 * mallocPhysCost 32) (sa1 - 2 * mallocSlotsCost 32) ∗
            ptsTo addrStrPtr dqAddr addrStr) ⊢
          (∃ₛ pa sa : Nat, ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
            ConsumeMessageKeyResultOwn m.Block sretPtr .full (ret.1.map MessageKeyGenVal.seed) ∗
            RatchetStateOwn m.Block rsPtr .full ret.2 ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
            ptsToUninit ckPtr 36 ∗ ptsTo addrStrPtr dqAddr addrStr ∗ m.Heap pa sa) := by
        intro pa1 sa1 hp_out hs_out
        refine Entails.trans ?_ (sepExists_intro _ (pa1 - 2 * mallocPhysCost 32))
        refine Entails.trans ?_ (sepExists_intro _ (sa1 - 2 * mallocSlotsCost 32))
        rw [pure_eq_emp ⟨hp_out, hs_out⟩, emp_sepConj]; sep_frame
      have hfinish50c := fun (r50c : MachineRegs) (rsMid : RatchetState) (ckc : ChainKey)
          (pa1 sa1 : Nat)
          (hp_ovf : ckc.index = BitVec.allOnes 32 →
            (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic)
          (hp_none : rsMid.findReceiverChainIndex theirEk = none →
            (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic)
          (hres : ∀ ci chMid, ckc.index ≠ BitVec.allOnes 32 →
            rsMid.findReceiverChainIndex theirEk = some ci → rsMid.receiverChains[ci]? = some chMid →
            RatchetState.consumeMessageKey F theirEk ck counter msgType rs =
              (.ok (ckc.messageKeys F),
                { rsMid with
                  receiverChains :=
                    rsMid.receiverChains.set ci { chMid with chainKey := some (step1 F ckc) } }))
          (hpa2 : 2 * mallocPhysCost 32 ≤ pa1) (hsa2 : 2 * mallocSlotsCost 32 ≤ sa1)
          (hp_out : physAvail - physNeed ≤ pa1 - 2 * mallocPhysCost 32)
          (hs_out : slotsAvail - slotsNeed ≤ sa1 - 2 * mallocSlotsCost 32)
          (h5_sp : r50c.sp = spF) (h5_fp : r50c.x29 = spF + 384#64)
          (h5_21 : r50c.x21 = ckPtr) (h5_23 : r50c.x23 = rsPtr)
          (h5_26 : r50c.x26 = theirEkPtr) (h5_27 : r50c.x27 = spF + 256#64)
          (hw28_50c : r50c.x28.truncate 32 = ckc.index) (hs50c : SessionClone0.SimdCsEq rb0 r50c) =>
        Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
          sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (hpost_lift pa1 sa1 hp_out hs_out)))))
          (consume_post_loop_at_50c m F abortPre rb0 r50c sretPtr rsPtr theirEkPtr ckPtr dqEk
            rsMid theirEk ckc (RatchetState.consumeMessageKey F theirEk ck counter msgType rs)
            pa1 sa1 panicStack stackRem (ptsTo addrStrPtr dqAddr addrStr)
            hpl hcode hrt hm hhmac hfindIdx hp_ovf hp_none hadd_ovf
            (fun hp => hexpect_post hp pa1 sa1
              (Nat.le_trans ph_phys_le_2mp32 hpa2) (Nat.le_trans ph_slots_le_2ms32 hsa2))
            hres hsp_bound hsp_al hst_hmac hst_alloc hst_free hst_panic hpa2 hsa2
            hsret_al hsret_bnd h5_sp h5_fp h5_21 h5_23 h5_26 h5_27 hw28_50c hs50c)
      sym_steps to 0x34c
      sym_branch hhs_eq
      · have heq_ctr : ck.index = counter := by
          rw [hw28_3, hw20_3] at hhs_eq
          simp only [decide_eq_true_eq] at hhs_eq; bv_omega
        have hnl : ¬(ck.index < counter ∧ (counter - ck.index).toNat ≤ rs.maxForwardJumps) := by
          intro ⟨hlt, _⟩; rw [heq_ctr] at hlt; exact BitVec.lt_irrefl counter hlt
        have hphys := hphys_nl hnl; have hslots := hslots_nl hnl
        have hnlt : ¬ (counter < ck.index) := BitVec.not_lt.mpr hle
        have hjump0 : (counter - ck.index).toNat = 0 := by rw [heq_ctr]; simp
        have hpn_eq : ratchetConsumeMkPhysNeed rs ck counter =
            2 * mallocPhysCost 32 + 11 * reallocPhysCost 20000 := by
          simp only [ratchetConsumeMkPhysNeed, hnlt, hjump0, Nat.not_lt_zero, ↓reduceIte, Nat.zero_add]
        have hsln_eq : ratchetConsumeMkSlotsNeed rs ck counter =
            2 * mallocSlotsCost 32 + 11 * reallocSlotsCost 20000 := by
          simp only [ratchetConsumeMkSlotsNeed, hnlt, hjump0, Nat.not_lt_zero, ↓reduceIte, Nat.zero_add]
        refine reaches_forget_ptsTo (spF + 124#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
        sep_rw [Entails.of_eq (merge_96_to_160 spF)]
        sym_bind_regs r50c
        refine Reaches.mono_pre (by sep_frame)
          (hfinish50c r50c rs ck physAvail slotsAvail
            (fun hall => (consumeMessageKey_panic_iff_thm F rs theirEk ck counter msgType).mpr
              ⟨hle, hjump_le, Or.inl (heq_ctr.symm.trans hall)⟩)
            (fun hnone => (consumeMessageKey_panic_iff_thm F rs theirEk ck counter msgType).mpr
              ⟨hle, hjump_le, Or.inr hnone⟩)
            (fun ci chMid hne hci hchMid => by
              obtain ⟨ch, hch, hadv⟩ := consumeMessageKey_advance_thm F rs theirEk ck counter msgType
                (by rwa [← heq_ctr]) hle hjump_le ci hci hchains
              cases Option.some.inj (hch.symm.trans hchMid)
              have hlen_mk := (hchains chMid (mem_of_getElem?_some rs.receiverChains ci chMid hchMid)).1
              change (RatchetState.consumeMessageKey F theirEk ck counter msgType).exec rs = _
              rw [hadv]; dsimp only; rw [hjump0]
              have hc0 : chainStepN F 0 ck = ck := rfl
              have hsk0 : skippedKeys F 0 ck ++ chMid.messageKeys = chMid.messageKeys := rfl
              rw [hc0, hsk0, List.take_of_length_le hlen_mk]; rfl)
            (by rw [hpn_eq] at hphys; omega) (by rw [hsln_eq] at hslots; omega)
            (by rw [hpn_eq] at hphys; omega) (by rw [hsln_eq] at hslots; omega)
            rfl rfl rfl rfl rfl rfl hw28_3 (simdCsEq_v8_15 hs344))
      · have hlt_ctr : ck.index < counter := by
          rw [hw28_3, hw20_3] at hhs_eq
          simp only [decide_eq_false_iff_not] at hhs_eq; bv_omega
        refine Reaches.mono_pre (sepConj_mono_left _ (intro_ro_atom cst16_off170Atom hro170)) ?_
        sym_open_inv as ⟨_h170_al, h170_bnd⟩
        have h170_64 : (pl.atomAddr cst16_off170Atom.id).toNat + 16 ≤ 2 ^ 64 := by omega
        sym_steps to 0x360
        rw [show leBytes128 (word128OfBytesLE cst16_off170Atom.bytes 0) =
          leBytes64 0#64 ++ leBytes64 32#64 by decide]
        sym_bind_regs r360
        have hregs360 : StepIterRegs rb0 spF rsPtr theirEkPtr ckPtr ck.index r360 :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hw28_3, simdCsEq_v8_15 hs344⟩
        refine Reaches.mono_pre (by sep_frame)
          (hloop_360 rb0 r360
            (ptsToUninit sretPtr 0x58 ∗ ptsToUninit spF 88 ∗
              ptsToU64 (spF + 88#64) .full sretPtr ∗ ptsToUninit (spF + 112#64) 12 ∗
              ptsToUninit (spF + 128#64) 32 ∗ ptsToUninit (spF + 192#64) 64 ∗
              ptsToUninit (spF + 288#64) 96 ∗ ConsumeSavedRegs spF rb0 ∗
              ptsTo addrStrPtr dqAddr addrStr)
            _ hlt_ctr hjump_le hchains hpn_le hsln_le hsp_al
              (Nat.le_trans (Nat.add_le_add_left (by decide : 384 ≤ 480) _) hf_bnd) hregs360 ?_)
        intro ci ch0 r50c pa1 sa1 hci hch0 hregs50c hpa2 hsa2 hp_out hs_out
        set jump := (counter - ck.index).toNat
        set ckc := chainStepN F jump ck
        set chMid : ReceiverChain :=
          { ch0 with
            messageKeys := (skippedKeys F jump ck ++ ch0.messageKeys).take maxMessageKeys }
        set rsMid : RatchetState := { rs with receiverChains := rs.receiverChains.set ci chMid }
        have hidx_ckc : ckc.index = counter :=
          chainStepN_index_eq F jump ck counter (index_toNat_add_sub_eq ck counter hle)
        have hci_mid : rsMid.findReceiverChainIndex theirEk = some ci := by
          rw [findReceiverChainIndex_set_thm rs theirEk ci chMid ⟨ch0, hch0, rfl⟩, hci]
        have hch_mid : rsMid.receiverChains[ci]? = some chMid :=
          getElem?_set_eq_of_some rs.receiverChains ci ch0 chMid hch0
        obtain ⟨h5_sp, h5_fp, _, h5_21, h5_23, h5_26, h5_27, h5_28, hs50c⟩ := hregs50c
        refine reaches_forget_ptsTo (spF + 96#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
        refine reaches_forget_ptsTo (spF + 124#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
        sep_rw [Entails.of_eq (merge_96_to_160 spF)]
        refine Reaches.mono_pre (by sep_frame)
          (hfinish50c r50c rsMid ckc pa1 sa1
            (fun hall => (consumeMessageKey_panic_iff_thm F rs theirEk ck counter msgType).mpr
              ⟨hle, hjump_le, Or.inl (hidx_ckc.symm.trans hall)⟩)
            (fun hnone => absurd (hci_mid.symm.trans hnone) (by simp))
            (fun ci' chMid' hne hci' hch' => by
              cases Option.some.inj (hci'.symm.trans hci_mid)
              cases Option.some.inj (hch'.symm.trans hch_mid)
              obtain ⟨ch, hch, hadv⟩ := consumeMessageKey_advance_thm F rs theirEk ck counter
                msgType (by rwa [← hidx_ckc]) hle hjump_le ci hci hchains
              cases Option.some.inj (hch.symm.trans hch0)
              change (RatchetState.consumeMessageKey F theirEk ck counter msgType).exec rs = _
              rw [hadv]; dsimp only [rsMid, chMid]; rw [set_set_eq]; rfl)
            hpa2 hsa2 hp_out hs_out h5_sp h5_fp h5_21 h5_23 h5_26 h5_27
            (h5_28.trans hidx_ckc.symm) hs50c)
    · exfalso
      have hmax_lt : rs.maxForwardJumps < (counter - ck.index).toNat := by
        simp only [decide_eq_false_iff_not, BitVec.not_le, BitVec.lt_def,
          ofNat64_toNat hmaxJumps] at hhs_jmp
        have hz : (BitVec.zeroExtend 64 (counter - ck.index)).toNat = (counter - ck.index).toNat := by bv_omega
        rwa [hz] at hhs_jmp
      exact herr (Or.inl ⟨hle, hmax_lt⟩)
  · exfalso
    exact herr (Or.inr (by simp only [decide_eq_false_iff_not] at hhs_ctr; bv_omega))

set_option hygiene false in
local macro "ratchet_sym_thm" name:ident
    " aPre " aPre:bracketedBinder* " pStk " pStk:bracketedBinder*
    " bnd " bnd:bracketedBinder* " hstk " hstk:bracketedBinder*
    " pan " pan:bracketedBinder* " : " ret:term " := " body:term : command =>
  `(theorem $name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep}
      {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
      (m : MallocngIface onExit pl) (F : ShaCompress) $aPre*
      (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
      (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32)
      (msgType : MessageType) (addrStr : List (BitVec 8))
      (physAvail slotsAvail physNeed slotsNeed : Nat) $pStk* (stackNeed : Nat) $bnd*
      (hphys : ratchetConsumeMkPhysNeed rs ck counter ≤ physNeed)
      (hslots : ratchetConsumeMkSlotsNeed rs ck counter ≤ slotsNeed) $hstk*
      (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
      (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
      (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
      (hcmk : ctx ⊢ ProtocolConsumeMkCtx pl)
      (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
      (hlog : ctx ⊢ MaxLogOffCtx pl) (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
      (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
      (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
      (hmemmove : ∀ b bs d s, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec b bs d s))
      $pan*
      (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
      (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
      AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx $ret := $body)

ratchet_sym_thm ratchet_consume_message_key_abort_sym_ok
  aPre (abortPre : SepProp) pStk (panicStack : Nat) bnd
  hstk (hstack : ratchetConsumeMkStackNeed m panicStack ≤ stackNeed)
  pan (hpanic : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
        AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack abortPre)) :
  (ratchetConsumeMessageKeyAbortSpec F m.Heap m.Block abortPre sretPtr rsPtr theirEkPtr ckPtr
    addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
    physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  unfold ratchetConsumeMessageKeySym; rw [hpl.sym_05]
  refine ratchet_consume_message_key_abort_at_gen_ok m F abortPre sretPtr rsPtr theirEkPtr ckPtr
    addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr physAvail slotsAvail physNeed
    slotsNeed panicStack stackNeed (fun _ => hphys) (fun _ => hslots) hstack hpl hcore hcrypto
    hsess hfind hcmk hro hrt hm hlog hextCrypto hbb hmemset hmemmove
    (fun hp paP saP _ _ => optionExpectAt_of_hook m.Heap panicStack _ 52 _ paP saP abortPre hpl hrt (hpanic hp))
    (fun hp => panicConstAddAt_of_hook panicStack _ abortPre hpl hrt (hpanic hp))
    (fun rb0 r360 Frame post hlt_ctr hjump_le hchains hpn_le hsln_le hsp_al hf_bnd hregs360 hcont => ?_)
    hlog_align hlog_bnd
  have hle : ck.index ≤ counter := BitVec.le_of_lt hlt_ctr
  have hnlt : ¬ (counter < ck.index) := BitVec.not_lt.mpr hle
  have hnjmp : ¬ (rs.maxForwardJumps < (counter - ck.index).toNat) := Nat.not_lt.mpr hjump_le
  have hpn_eq : ratchetConsumeMkPhysNeed rs ck counter =
      ((counter - ck.index).toNat + 2) * mallocPhysCost 32 + 11 * reallocPhysCost 20000 := by
    simp only [ratchetConsumeMkPhysNeed, hnlt, hnjmp, ↓reduceIte]
  have hsln_eq : ratchetConsumeMkSlotsNeed rs ck counter =
      ((counter - ck.index).toNat + 2) * mallocSlotsCost 32 + 11 * reallocSlotsCost 20000 := by
    simp only [ratchetConsumeMkSlotsNeed, hnlt, hnjmp, ↓reduceIte]
  have hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl :=
    Entails.trans hcmk (by unfold ProtocolConsumeMkCtx; sep_cancel)
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  have hhmac := fun paH saH outPtr keyPtr dataPtr dqK dqD key data =>
    hmac_sha256_atom_ok F (m.Heap paH saH) outPtr keyPtr dataPtr dqK dqD key data
      hcrypto hpl.no_veneers (hextCrypto.sha256_compress_ok paH saH) hmemcpy hmemset
  have hfindIdx := fun bufPtr dqRs rcs =>
    find_receiver_chain_index_atom_ok m.Block bufPtr theirEkPtr dqRs dqEk rcs theirEk
      hpl hcore hfind hro hlog hbb hlog_align hlog_bnd
  refine advance_chain_loop_at_360 m F abortPre rb0 r360 (rb0.sp - 480#64) rsPtr theirEkPtr ckPtr
    dqEk rs theirEk ck counter msgType physAvail slotsAvail panicStack _ Frame post hpl halloc
    hcode hrt hm hhmac hfindIdx hmemmove
    (fun hp => optionExpectAt_of_hook m.Heap panicStack _ 47 _ _ _ abortPre hpl hrt (hpanic hp))
    hsp_al hf_bnd (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    hlt_ctr hjump_le hchains (by rw [hpn_eq, Nat.add_mul] at hphys; omega)
    (by rw [hsln_eq, Nat.add_mul] at hslots; omega) hregs360 ?_
  intro ci ch0 r50c pa1 sa1 hci hch0 hregs50c hpa1 hsa1
  exact hcont ci ch0 r50c pa1 sa1 hci hch0 hregs50c
    (by rw [hpn_eq, Nat.add_mul] at hphys; omega) (by rw [hsln_eq, Nat.add_mul] at hslots; omega)
    (by rw [hpn_eq, Nat.add_mul] at hphys; omega) (by rw [hsln_eq, Nat.add_mul] at hslots; omega)

/-! ## 3. Corollaries for `DoubleRatchet2a.ratchetConsumeMessageKeySpec` (`abortPre := emp`) -/

ratchet_sym_thm ratchet_consume_message_key_sym_ok
  aPre pStk (panicStack : Nat)
  bnd (hdqCk : dqCk = .full := by rfl) (hchains : ChainsOk rs) (hmaxJumps : rs.maxForwardJumps < 2 ^ 64)
  hstk (hstack : ratchetConsumeMkStackNeed m panicStack ≤ stackNeed)
  pan (hpanic : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
        AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack emp)) :
  (ratchetConsumeMessageKeySpec F m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
    dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
    physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  ratchet_consume_message_key_spec_of_abort hdqCk hchains hmaxJumps
    (ratchet_consume_message_key_abort_sym_ok m F emp sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
      dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr physAvail slotsAvail physNeed slotsNeed
      panicStack stackNeed hphys hslots hstack hpl halloc hcore hcrypto hsess hfind hcmk hro hrt hm
      hlog hextCrypto hbb hmemset hmemmove hpanic hlog_align hlog_bnd)

ratchet_sym_thm ratchet_consume_message_key_valid_sym_ok
  aPre pStk
  bnd (hdqCk : dqCk = .full := by rfl) (hchains : ChainsOk rs) (hmaxJumps : rs.maxForwardJumps < 2 ^ 64)
      (hvalid : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 ≠ .error .panic)
  hstk (hstack : ratchetConsumeMkStackNeed m 0 ≤ stackNeed) pan :
  (ratchetConsumeMessageKeySpec F m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
    dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
    physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  ratchet_consume_message_key_sym_ok m F sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr
    rs theirEk ck counter msgType addrStr physAvail slotsAvail physNeed slotsNeed 0 stackNeed
    hdqCk hchains hmaxJumps hphys hslots hstack hpl halloc hcore hcrypto hsess hfind hcmk hro hrt hm hlog
    hextCrypto hbb hmemset hmemmove (fun hp => absurd hp hvalid) hlog_align hlog_bnd

end LibsignalBinary.Proofs.Protocol.DoubleRatchet2
