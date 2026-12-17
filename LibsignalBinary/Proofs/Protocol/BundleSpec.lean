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
public import LibsignalBinary.Specifications.LibsignalTripleRatchetRepr
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs
public import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.BundleSpec1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.BundleSpec2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4f4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4g -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4h1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4h5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4h -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4i5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4i -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c3b
import LibsignalBinary.Proofs.Protocol.SessionMerge2a

/-!
# Pooled `.gib2` Contracts & Top-Level `ProtocolSatisfiesFull` (`Protocol.BundleSpec`)

Defines `ProtocolPoolExtDeps` and `ProtocolPoolAllocContracts` for the `.gib2` pooled `mallocng`
contracts (`PoolAlloc3`..`PoolAlloc5` and `PoolAllocRatchet`), and packages the complete subsystem
contract bundle `ProtocolSatisfiesFull` (`0-sorry`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.BundleSpec

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac GName SepProp SepPersistent Entails emp sepExists_mono sepExists_sepConj_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface MallocngPlacement mkMallocngIfaceGib2)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt memmoveAtom memsetUninitSpec)
open VerifiedLibraries.RustStd (divergeSpec)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey ChainKey SignalMessage MessageType RatchetState
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (cliAbortStderrBanners)
open CryptoVerification.SessionModel (ChainsOk)
open LibsignalBinary.Proofs.Runtime.Defs (panicWithHookSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PANIC_HOOK_STACK CliPanicLocContracts PanicLocationAt panicBannerBytes
)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolCryptoCtx
  ProtocolSessionCoreCtx ProtocolRatchetPqxdhCtx ProtocolMergedRoCtx
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolExtRoCtx)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolFullPlacement ProtocolFullLoadedCtx
  ProtocolCodecsCoreNoTryFromCtx ProtocolCodecsCoreCtx protocolCodecsCoreCtx_to_noTryFrom
  ProtocolRatchetCoreCtx ProtocolSessionSerializeCtx ProtocolFindRecvChainCtx ProtocolConsumeMkCtx
  protocolFullLoadedCtx_to_allocDrop protocolFullLoadedCtx_to_core
  protocolFullLoadedCtx_to_crypto protocolFullLoadedCtx_to_codecsCore
  protocolFullLoadedCtx_to_sessionCore protocolFullLoadedCtx_to_ratchetCore
  protocolFullLoadedCtx_to_sessionSerialize protocolFullLoadedCtx_to_findRecvChain
  protocolFullLoadedCtx_to_consumeMk protocolExtRoCtx_to_mergedRo
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolSessionSerializeCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.Placement (subtleBlackBoxDalekSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (subtleBlackBoxU8Spec)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (
  preKeyRecordDeserializeSym FILE_CAP preKeyRecordDeserializeSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (prostDecodeSubStack)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (RdlReallocShrinkOk)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (smTryFromStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7 (
  signalMessageTryFromSym signalMessageTryFromSpec signalMessageTryFromFullSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (pksmTryFromSym pksmTryFromSpec)
open LibsignalBinary.Proofs.Protocol.CodecsPksm3 (pksmTryFromWiredStackNeed)
open LibsignalBinary.Proofs.Protocol.CoreVerify3a (identityKeyPairTryFromSym identityKeyPairTryFromSpec)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (sessionRecordDeserializeSym sessDec)
open LibsignalBinary.Proofs.Protocol.SessionRecord6a (sessionRecordDeserializeSpec)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionEncode5a (sessionRecordSerializeSym)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ProtocolMergeExtDeps)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (ratchetConsumeMessageKeySym)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (ratchetConsumeMkStackNeed ratchetConsumeMessageKeySpec)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2 (ratchetConsumeMessageKeyAbortSpec)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (protoChainCloneAtom protoChainCloneCostSpec)
open LibsignalBinary.Proofs.Protocol.PoolAlloc2 (CodecCloneHeap64)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3a (
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots64
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (
  CODEC_POOL_PHYS CODEC_POOL_SLOTS PoolSerializeBounded
  sessionRecordSerializePoolSpec session_record_serialize_pool_sym_ok
  session_record_serialize_pool_of_chain_sym_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4a (
  KEY_CODEC_POOL_PHYS KEY_CODEC_POOL_SLOTS TRY_FROM_POOL_PHYS TRY_FROM_POOL_SLOTS
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (decodeVarintSlowOk_of_atom)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4f4 (
  identityKeyPairTryFromDirectSpec
  identity_key_pair_try_from_pool_sym_ok identity_key_pair_try_from_pool_32k_sym_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4g (
  preKeyRecordDeserializeDirectSpec
  pre_key_record_deserialize_pool_sym_ok pre_key_record_deserialize_pool_32k_sym_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4h1 (SM_POOL_PHYS SM_POOL_SLOTS)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4h5 (
  signalMessageTryFromCapSpec signalMessageTryFromFullCapSpec
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4h (
  signal_message_try_from_full_cap_pool_sym_ok signal_message_try_from_full_pool_sym_ok
  signal_message_try_from_cap_pool_sym_ok signal_message_try_from_pool_sym_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4i5 (pksmTryFromCapSpec)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4i (
  pksm_try_from_cap_pool_sym_ok pksm_try_from_pool_sym_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c3b (DeserExtDeps)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (PoolDeserializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5 (session_record_deserialize_pool_sym_ok)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (
  ProtocolRatchetPanicPlacement ProtocolRatchetPanicRoCtx ProtocolRatchetPanicCoreRoCtx
)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet (
  CONSUME_MK_POOL_PHYS CONSUME_MK_POOL_SLOTS
  abiCallOk_frame_conseq mallocngWithFrame
  mallocngWithFrame_ctx mallocngWithFrame_heap mallocngWithFrame_heapCore mallocngWithFrame_block
  mallocngWithFrame_mallocStackNeed mallocngWithFrame_reallocStackNeed mallocngWithFrame_freeStackNeed
  ratchet_consume_message_key_abort_pool_sym_ok
  ratchet_consume_message_key_abort_loc_pool_sym_ok
  ratchet_consume_message_key_abort_loc_pool_core_sym_ok
  ratchet_consume_message_key_pool_sym_ok
  ratchet_consume_message_key_valid_pool_sym_ok
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom
  str1_1_off4dAtom
)

export LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (
  ProtocolRatchetPanicPlacement ProtocolRatchetPanicRoCtx ProtocolRatchetPanicCoreRoCtx
)
export LibsignalBinary.Proofs.Protocol.PoolAllocRatchet (
  abiCallOk_frame_conseq mallocngWithFrame
  mallocngWithFrame_ctx mallocngWithFrame_heap mallocngWithFrame_heapCore
)
export LibsignalBinary.Proofs.Protocol.PoolAllocRatchet (
  mallocngWithFrame_block mallocngWithFrame_mallocStackNeed
  mallocngWithFrame_reallocStackNeed mallocngWithFrame_freeStackNeed
)
open LibsignalBinary.Proofs.Protocol.BundleSpec1 (
  ProtocolFullExtDeps memmove_in_buf_of_deps
  ProtocolCoreContracts ProtocolCodecContracts
  protocolCoreContracts_holds protocolCodecContracts_holds
)
open LibsignalBinary.Proofs.Protocol.BundleSpec2 (
  ProtocolSessionContracts ProtocolRatchetPqxdhContracts
  protocolSessionContracts_holds protocolRatchetPqxdhContracts_holds
)

set_option hygiene false in
local macro "gib2Raw" : term =>
  `(mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)

set_option hygiene false in
local macro "gib2Framed" : term =>
  `(mallocngWithFrame (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) heapFrame)

/-! ## 1. Pooled `.gib2` `mallocng` External Dependencies & Contracts (`ProtocolPoolAllocContracts`) -/

/-- External runtime/wire/crypto dependencies for `.gib2` pooled `mallocng` contracts
(`mallocngWithFrame (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ) heapFrame`). -/
structure ProtocolPoolExtDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (heapFrame : SepProp)
    (F : ShaCompress) (Rep : EdPointRep)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)) : Prop where
  runtimeCtx : ctx ⊢ RuntimeLoadedCtx pl
  mallocCtx : ctx ⊢ (gib2Raw).Ctx
  maxLogOff : ctx ⊢ MaxLogOffCtx pl
  wireMod : WireSatisfiesModule pl
  wireCtx : ctx ⊢ WireLoadedCtx pl
  wire : ProtocolExtWire onExit pl ctx gib2Raw
  varintSlowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl
  realloc_shrink_ok : RdlReallocShrinkOk ctx gib2Raw
  crypto : ProtocolExtCrypto onExit pl ctx (fun _ _ => heapFrame) F Rep kyberDecaps
  subtle_black_box_dalek_ok :
    AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec
  memset_ok : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec
  memmoveCode : ctx ⊢ CodeAtomLoaded memmoveAtom pl
  ndef_memcpy : pl.undefWeak "memcpy" = false := by decide

/-- Pooled deserialization contracts independent of `SignalMessage::try_from` (requiring only
`ProtocolCodecsCoreNoTryFromCtx` + `ProtocolSessionCoreCtx`). -/
structure ProtocolPoolCodecNoTryFromContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (heapFrame : SepProp) : Prop where
  identity_key_pair_try_from_pool_ok : ∀ sretPtr slicePtr dqSlice bs pa sa codecPhys codecSlots st,
    KEY_CODEC_POOL_PHYS ≤ codecPhys → KEY_CODEC_POOL_SLOTS ≤ codecSlots →
    224 + prostDecodeSubStack gib2Raw ≤ st →
    let m := gib2Framed
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs pa sa codecPhys codecSlots st)
  identity_key_pair_try_from_pool_32k_ok : ∀ sretPtr slicePtr dqSlice bs pa sa codecPhys codecSlots,
    KEY_CODEC_POOL_PHYS ≤ codecPhys → KEY_CODEC_POOL_SLOTS ≤ codecSlots →
    let m := gib2Framed
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromDirectSpec m sretPtr slicePtr dqSlice bs pa sa codecPhys codecSlots)
  pre_key_record_deserialize_pool_ok : ∀ sretPtr slicePtr dqSlice bs pa sa pn sn st,
    KEY_CODEC_POOL_PHYS ≤ pn → KEY_CODEC_POOL_SLOTS ≤ sn →
    208 + prostDecodeSubStack gib2Raw ≤ st →
    let m := gib2Framed
    AbiCallOk onExit (pl.symAddr preKeyRecordDeserializeSym) ctx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dqSlice bs pa sa pn sn st)
  pre_key_record_deserialize_pool_32k_ok : ∀ sretPtr slicePtr dqSlice bs pa sa pn sn,
    KEY_CODEC_POOL_PHYS ≤ pn → KEY_CODEC_POOL_SLOTS ≤ sn →
    let m := gib2Framed
    AbiCallOk onExit (pl.symAddr preKeyRecordDeserializeSym) ctx
      (preKeyRecordDeserializeDirectSpec m sretPtr slicePtr dqSlice bs pa sa pn sn)
  session_record_deserialize_pool_ok : ∀ sretPtr slicePtr dqSlice bs pa sa codecPhys codecSlots,
    PoolDeserializeBounded bs → CODEC_POOL_PHYS ≤ codecPhys → CODEC_POOL_SLOTS ≤ codecSlots →
    let m := gib2Framed
    AbiCallOk onExit (pl.symAddr sessionRecordDeserializeSym) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs pa sa codecPhys codecSlots)

set_option hygiene false in
local macro "pool_try_from_ty" sym:ident spec:ident phys:ident slots:ident stk:ident "[" extra:term,* "]" : term => do
  let tail ← `($phys ≤ pn → $slots ≤ sn → $stk gib2Raw ≤ st →
    let m := gib2Framed
    AbiCallOk onExit (pl.symAddr $sym) ctx
      ($spec m.Heap m.Block sretPtr slicePtr dqSlice bs pa sa pn sn st))
  let body ← extra.getElems.foldrM (fun h acc => `($h → $acc)) tail
  `(∀ sretPtr slicePtr dqSlice bs pa sa pn sn st, $body)

/-- Core codec subset of `ProtocolPoolAllocContracts`: the 11 pooled deserialization/decoding
contracts requiring only `ProtocolCodecsCoreCtx` + `ProtocolRatchetCoreCtx` (no
`ProtocolSessionSerializeCtx`, `ProtocolFindRecvChainCtx`, `ProtocolConsumeMkCtx`, or
`ProtocolCryptoCtx`). -/
structure ProtocolPoolCodecContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (heapFrame : SepProp) : Prop extends
    ProtocolPoolCodecNoTryFromContracts onExit pl ctx hplM muslDeps auxvPtr pairs
      randPtr rand16 secureByte γ heapFrame where
  signal_message_try_from_full_cap_pool_ok :
    pool_try_from_ty signalMessageTryFromSym signalMessageTryFromFullCapSpec SM_POOL_PHYS SM_POOL_SLOTS smTryFromStackNeed []
  signal_message_try_from_full_pool_ok :
    pool_try_from_ty signalMessageTryFromSym signalMessageTryFromFullSpec SM_POOL_PHYS SM_POOL_SLOTS smTryFromStackNeed
      [bs.length ≤ FILE_CAP]
  signal_message_try_from_cap_pool_ok :
    pool_try_from_ty signalMessageTryFromSym signalMessageTryFromCapSpec SM_POOL_PHYS SM_POOL_SLOTS smTryFromStackNeed
      [∀ sm, SignalMessage.tryFrom protoSignalCodec bs = .ok sm → sm.addresses = none]
  signal_message_try_from_pool_ok :
    pool_try_from_ty signalMessageTryFromSym signalMessageTryFromSpec SM_POOL_PHYS SM_POOL_SLOTS smTryFromStackNeed
      [bs.length ≤ FILE_CAP, ∀ sm, SignalMessage.tryFrom protoSignalCodec bs = .ok sm → sm.addresses = none]
  pksm_try_from_cap_pool_ok :
    pool_try_from_ty pksmTryFromSym pksmTryFromCapSpec TRY_FROM_POOL_PHYS TRY_FROM_POOL_SLOTS pksmTryFromWiredStackNeed []
  pksm_try_from_pool_ok :
    pool_try_from_ty pksmTryFromSym pksmTryFromSpec TRY_FROM_POOL_PHYS TRY_FROM_POOL_SLOTS pksmTryFromWiredStackNeed
      [bs.length ≤ FILE_CAP]

set_option hygiene false in
local macro "pool_cmk_abort_ty" "[" extra:term,* "]" : term => do
  let ret ← `(let m := gib2Framed
    AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
      (ratchetConsumeMessageKeyAbortSpec F m.Heap m.Block abortPre sretPtr rsPtr theirEkPtr
        ckPtr addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr pa sa pn sln sn))
  let body ← extra.getElems.foldrM (fun h acc => `($h → $acc)) ret
  `(∀ abortPre sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr
      (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey) counter (msgType : MessageType)
      addrStr pa sa pn sln panicStack sn,
      rs.maxForwardJumps ≤ 25000 → CONSUME_MK_POOL_PHYS ≤ pn → CONSUME_MK_POOL_SLOTS ≤ sln →
      ratchetConsumeMkStackNeed gib2Raw panicStack ≤ sn → $body)

set_option hygiene false in
local macro "pool_cmk_spec_ty" binders:ident* "[" extra:term,* "]" : term => do
  let ret ← `(let m := gib2Framed
    AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
      (ratchetConsumeMessageKeySpec F m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
        dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr pa sa pn sln sn))
  let body ← extra.getElems.foldrM (fun h acc => `($h → $acc)) ret
  `(∀ sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr
      (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey) counter (msgType : MessageType)
      addrStr pa sa pn sln $binders*,
      dqCk = .full → ChainsOk rs → rs.maxForwardJumps ≤ 25000 → $body)

structure ProtocolPoolAllocContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (heapFrame : SepProp) (F : ShaCompress) : Prop extends
    ProtocolPoolCodecContracts onExit pl ctx hplM muslDeps auxvPtr pairs
      randPtr rand16 secureByte γ heapFrame where
  session_record_serialize_pool_ok :
    ∀ sretPtr recPtr dqRec prev (curr : Option ProtoSessionData) pa sa codecPhys codecSlots,
      PoolSerializeBounded prev curr → CODEC_POOL_PHYS ≤ codecPhys → CODEC_POOL_SLOTS ≤ codecSlots →
      let m := gib2Framed
      AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) ctx
        (sessionRecordSerializePoolSpec m sessEnc sretPtr recPtr dqRec prev curr pa sa codecPhys codecSlots)
  ratchet_consume_message_key_abort_pool_ok :
    pool_cmk_abort_ty [(RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack abortPre)]
  ratchet_consume_message_key_abort_loc_pool_ok :
    pool_cmk_abort_ty [PANIC_HOOK_STACK ≤ panicStack, ProtocolRatchetPanicPlacement pl,
      ctx ⊢ ProtocolRatchetPanicRoCtx pl,
      (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
        CliPanicLocContracts onExit pl ctx (gib2Framed).Heap abortPre]
  ratchet_consume_message_key_pool_ok :
    pool_cmk_spec_ty panicStack sn [CONSUME_MK_POOL_PHYS ≤ pn, CONSUME_MK_POOL_SLOTS ≤ sln,
      ratchetConsumeMkStackNeed gib2Raw panicStack ≤ sn,
      (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
        AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack emp)]
  ratchet_consume_message_key_valid_pool_ok :
    pool_cmk_spec_ty sn [(RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 ≠ .error .panic,
      CONSUME_MK_POOL_PHYS ≤ pn, CONSUME_MK_POOL_SLOTS ≤ sln,
      ratchetConsumeMkStackNeed gib2Raw 0 ≤ sn]

private theorem pre4_frame_heap {A B C H R : SepProp} :
    A ∗ B ∗ C ∗ (H ∗ R) ⊢ (A ∗ B ∗ C ∗ H) ∗ R :=
  Entails.of_eq (by sep_perm)

private theorem post3_frame_heap {B C H R : SepProp} :
    (B ∗ C ∗ H) ∗ R ⊢ B ∗ C ∗ (H ∗ R) :=
  Entails.of_eq (by sep_perm)

private theorem sepExists2_frame_heap4 {A : Nat → Nat → SepProp} {B C : SepProp}
    {H : Nat → Nat → SepProp} (R : SepProp) :
    (∃ₛ pa sa : Nat, A pa sa ∗ B ∗ C ∗ H pa sa) ∗ R ⊢
      ∃ₛ pa sa : Nat, A pa sa ∗ B ∗ C ∗ (H pa sa ∗ R) :=
  Entails.trans (Entails.of_eq (sepExists_sepConj_left _ R))
    (sepExists_mono fun pa =>
      Entails.trans (Entails.of_eq (sepExists_sepConj_left _ R))
        (sepExists_mono fun sa => Entails.of_eq (by sep_perm)))

section PoolTheorems

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {hplM : MallocngPlacement pl} {muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl}
  {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
  {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {γ : GName}
  {heapFrame : SepProp} {F : ShaCompress} {Rep : EdPointRep}
  {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}

/-- Constructs `ProtocolPoolExtDeps` from `ProtocolFullExtDeps` on
`mallocngWithFrame (mkMallocngIfaceGib2 ...) heapFrame` plus raw `.gib2` `wire` / `realloc_shrink_ok`
and `heapFrame`-keyed `ProtocolExtCrypto`. -/
theorem ProtocolPoolExtDeps.ofFullDeps {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (deps : ProtocolFullExtDeps onExit pl ctx gib2Framed F Rep kyberDecaps spqrInitB2A)
    (wireMod : WireSatisfiesModule pl) (wireCtx : ctx ⊢ WireLoadedCtx pl)
    (wire : ProtocolExtWire onExit pl ctx gib2Raw)
    (varintSlowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (realloc_shrink_ok : RdlReallocShrinkOk ctx gib2Raw)
    (crypto : ProtocolExtCrypto onExit pl ctx (fun _ _ => heapFrame) F Rep kyberDecaps) :
    ProtocolPoolExtDeps onExit pl ctx hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      heapFrame F Rep kyberDecaps :=
  { runtimeCtx := deps.ext.runtimeCtx, mallocCtx := deps.ext.mallocCtx, maxLogOff := deps.ext.maxLogOff
    wireMod, wireCtx, wire, varintSlowCode, realloc_shrink_ok, crypto
    subtle_black_box_dalek_ok := deps.supp.subtle_black_box_dalek_ok
    memset_ok := deps.memset_ok, memmoveCode := deps.memmoveCode, ndef_memcpy := deps.ndef_memcpy }

set_option hygiene false in
local macro "framePool" post:term:max body:term:max : term =>
  `(abiCallOk_frame_conseq heapFrame $body (Nat.le_refl _) (fun _ => pre4_frame_heap) (fun _ _ => $post))

/-- Builds `ProtocolPoolCodecNoTryFromContracts` using only `ProtocolCoreCtx`,
`ProtocolCodecsCoreNoTryFromCtx`, `ProtocolSessionCoreCtx`, `ProtocolAllocDropCtx`, and
`ProtocolMergedRoCtx`. -/
theorem protocolPoolCodecNoTryFromContracts_of_core
    (hpl : ProtocolFullPlacement pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (pdeps : ProtocolPoolExtDeps onExit pl ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ heapFrame F Rep kyberDecaps) :
    ProtocolPoolCodecNoTryFromContracts onExit pl ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ heapFrame :=
  let mGib2 := gib2Raw
  have hslow := decodeVarintSlowOk_of_atom pdeps.wire pdeps.varintSlowCode
    hpl.sym_spqr_varint_slow hpl.ven_spqr_varint_slow
  have hprost := protocolProstPrimitives_ok mGib2 hpl.core hcodecs halloc
    pdeps.runtimeCtx pdeps.mallocCtx pdeps.wire hslow
  have hd : DeserExtDeps onExit pl ctx :=
    ⟨hcodecs, pdeps.wireMod, pdeps.wireCtx, ⟨mGib2, pdeps.wire⟩,
     pdeps.varintSlowCode, hpl.sym_spqr_varint_slow, hpl.ven_spqr_varint_slow⟩
  have hext_m : ProtocolMergeExtDeps onExit pl ctx mGib2 :=
    ⟨hprost, pdeps.wire.prost_err_from_ok, pdeps.wire.prost_err_push_ok, hslow⟩
  { identity_key_pair_try_from_pool_ok := fun sretPtr slicePtr dqSlice bs pa sa cp cs st hpn hsn hst =>
      framePool (sepExists2_frame_heap4 heapFrame)
        (identity_key_pair_try_from_pool_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          sretPtr slicePtr dqSlice bs pa sa cp cs st hpn hsn hst hpl.core halloc hcore hcodecs
          pdeps.runtimeCtx pdeps.mallocCtx pdeps.maxLogOff hpl.log_align hpl.log_bnd pdeps.wire
          pdeps.wireMod pdeps.wireCtx pdeps.varintSlowCode hpl.sym_spqr_varint_slow hpl.ven_spqr_varint_slow)
    identity_key_pair_try_from_pool_32k_ok := fun sretPtr slicePtr dqSlice bs pa sa cp cs hpn hsn =>
      framePool post3_frame_heap
        (identity_key_pair_try_from_pool_32k_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          sretPtr slicePtr dqSlice bs pa sa cp cs hpn hsn hpl.core halloc hcore hcodecs
          pdeps.runtimeCtx pdeps.mallocCtx pdeps.maxLogOff hpl.log_align hpl.log_bnd pdeps.wire
          pdeps.wireMod pdeps.wireCtx pdeps.varintSlowCode hpl.sym_spqr_varint_slow hpl.ven_spqr_varint_slow)
    pre_key_record_deserialize_pool_ok := fun sretPtr slicePtr dqSlice bs pa sa pn sn st hpn hsn hst =>
      framePool (sepExists2_frame_heap4 heapFrame)
        (pre_key_record_deserialize_pool_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          sretPtr slicePtr dqSlice bs pa sa pn sn st hpn hsn hst hpl.core halloc hcodecs pdeps.runtimeCtx
          pdeps.mallocCtx pdeps.wire pdeps.wireMod pdeps.wireCtx pdeps.varintSlowCode
          hpl.sym_spqr_varint_slow hpl.ven_spqr_varint_slow)
    pre_key_record_deserialize_pool_32k_ok := fun sretPtr slicePtr dqSlice bs pa sa pn sn hpn hsn =>
      framePool post3_frame_heap
        (pre_key_record_deserialize_pool_32k_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          sretPtr slicePtr dqSlice bs pa sa pn sn hpn hsn hpl.core halloc hcodecs pdeps.runtimeCtx
          pdeps.mallocCtx pdeps.wire pdeps.wireMod pdeps.wireCtx pdeps.varintSlowCode
          hpl.sym_spqr_varint_slow hpl.ven_spqr_varint_slow)
    session_record_deserialize_pool_ok := fun sretPtr slicePtr dqSlice bs pa sa cp cs hbnd hcp hcs =>
      framePool (sepExists2_frame_heap4 heapFrame)
        (session_record_deserialize_pool_sym_ok hd hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          hext_m sretPtr slicePtr dqSlice bs pa sa cp cs hbnd hcp hcs
          hpl.core halloc hsess hmro pdeps.runtimeCtx pdeps.mallocCtx) }

set_option hygiene false in
local macro "frameSm" fn:ident "(" extra:ident* ")" : term =>
  `(fun sretPtr slicePtr dqSlice bs pa sa pn sn st $extra* hpn hsn hst =>
      framePool (sepExists2_frame_heap4 heapFrame)
        ($fn hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          sretPtr slicePtr dqSlice bs pa sa pn sn st $extra* hpn hsn hst
          hpl.core hcore hcodecs halloc hratCore hmro pdeps.maxLogOff pdeps.runtimeCtx pdeps.mallocCtx
          pdeps.wire pdeps.wireMod pdeps.wireCtx pdeps.varintSlowCode pdeps.realloc_shrink_ok
          hpl.sym_spqr_varint_slow hpl.ven_spqr_varint_slow hpl.log_align hpl.log_bnd))

/-- Builds `ProtocolPoolCodecContracts` using only `ProtocolCoreCtx`, `ProtocolCodecsCoreCtx`,
`ProtocolSessionCoreCtx`, `ProtocolRatchetCoreCtx`, `ProtocolAllocDropCtx`, and `ProtocolMergedRoCtx`. -/
theorem protocolPoolCodecContracts_of_core
    (hpl : ProtocolFullPlacement pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hratCore : ctx ⊢ ProtocolRatchetCoreCtx pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (pdeps : ProtocolPoolExtDeps onExit pl ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ heapFrame F Rep kyberDecaps) :
    ProtocolPoolCodecContracts onExit pl ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ heapFrame :=
  { toProtocolPoolCodecNoTryFromContracts := protocolPoolCodecNoTryFromContracts_of_core hpl hcore
      (Entails.trans hcodecs protocolCodecsCoreCtx_to_noTryFrom) hsess halloc hmro pdeps
    signal_message_try_from_full_cap_pool_ok := frameSm signal_message_try_from_full_cap_pool_sym_ok ()
    signal_message_try_from_full_pool_ok := frameSm signal_message_try_from_full_pool_sym_ok (hbs)
    signal_message_try_from_cap_pool_ok := frameSm signal_message_try_from_cap_pool_sym_ok (hno)
    signal_message_try_from_pool_ok := frameSm signal_message_try_from_pool_sym_ok (hbs hno)
    pksm_try_from_cap_pool_ok := frameSm pksm_try_from_cap_pool_sym_ok ()
    pksm_try_from_pool_ok := frameSm pksm_try_from_pool_sym_ok (hbs) }

set_option hygiene false in
local macro "poolProstOk" : term =>
  `(protocolProstPrimitives_ok gib2Raw hpl.core hcodecs halloc pdeps.runtimeCtx pdeps.mallocCtx pdeps.wire
      (decodeVarintSlowOk_of_atom pdeps.wire pdeps.varintSlowCode hpl.sym_spqr_varint_slow hpl.ven_spqr_varint_slow))

/-- Standalone `.gib2` pooled `SessionRecord::serialize` contract framed with `heapFrame`,
requiring only `ProtocolSessionSerializeCoreCtx` plus a custom `Chain::clone` contract. -/
theorem session_record_serialize_pool_with_frame_of_chain_ok {chainStack : Nat}
    (hpl : ProtocolFullPlacement pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hserCore : ctx ⊢ ProtocolSessionSerializeCoreCtx pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (pdeps : ProtocolPoolExtDeps onExit pl ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ heapFrame F Rep kyberDecaps)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (pa sa codecPhys codecSlots : Nat)
    (hbnd : PoolSerializeBounded prev curr)
    (hcp : CODEC_POOL_PHYS ≤ codecPhys) (hcs : CODEC_POOL_SLOTS ≤ codecSlots)
    (hchain : ∀ (pa5 sa5 : Nat) (sret src : BitVec 64) (ch : ProtoChainData) (pa sa : Nat),
      let m := gib2Raw
      AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx
        (protoChainCloneCostSpec (CodecCloneHeap64 γ pl pa5 sa5) m.Block m.Block
          amortizedProtoChainClonePhys amortizedProtoChainCloneSlots64
          sret src dqRec ch pa sa m.mallocStackNeed chainStack))
    (hcs_ge : 208 ≤ chainStack := by decide)
    (hcs_le : 1248 + chainStack ≤ 32768 := by decide) :
    let m := gib2Framed
    AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) ctx
      (sessionRecordSerializePoolSpec m sessEnc sretPtr recPtr dqRec prev curr pa sa codecPhys codecSlots) :=
  framePool (sepExists2_frame_heap4 heapFrame)
    (session_record_serialize_pool_of_chain_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ sretPtr recPtr dqRec prev curr pa sa codecPhys codecSlots hbnd hcp hcs
      hpl.core halloc hcodecs hsess hserCore pdeps.runtimeCtx pdeps.mallocCtx
      poolProstOk hchain hcs_ge hcs_le)

/-- Standalone `.gib2` pooled `SessionRecord::serialize` contract framed with `heapFrame`,
requiring `ProtocolSessionSerializeCtx` separately from `ProtocolPoolCodecContracts`. -/
theorem session_record_serialize_pool_with_frame_ok
    (hpl : ProtocolFullPlacement pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hser : ctx ⊢ ProtocolSessionSerializeCtx pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (pdeps : ProtocolPoolExtDeps onExit pl ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ heapFrame F Rep kyberDecaps)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (pa sa codecPhys codecSlots : Nat)
    (hbnd : PoolSerializeBounded prev curr)
    (hcp : CODEC_POOL_PHYS ≤ codecPhys) (hcs : CODEC_POOL_SLOTS ≤ codecSlots) :
    let m := gib2Framed
    AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) ctx
      (sessionRecordSerializePoolSpec m sessEnc sretPtr recPtr dqRec prev curr pa sa codecPhys codecSlots) :=
  framePool (sepExists2_frame_heap4 heapFrame)
    (session_record_serialize_pool_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      sretPtr recPtr dqRec prev curr pa sa codecPhys codecSlots hbnd hcp hcs
      hpl.core halloc hcodecs hsess hser pdeps.runtimeCtx pdeps.mallocCtx poolProstOk)

set_option hygiene false in
local macro "cmk_abort_loc_thm" name:ident hroB:bracketedBinder extraB:bracketedBinder*
    callFn:ident roArg:ident extraArgs:ident* : command => `(
  theorem $name
      (hpl : ProtocolFullPlacement pl)
      (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
      (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
      (hcmk : ctx ⊢ ProtocolConsumeMkCtx pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
      (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
      (pdeps : ProtocolPoolExtDeps onExit pl ctx hplM muslDeps auxvPtr pairs randPtr rand16
        secureByte γ heapFrame F Rep kyberDecaps)
      (abortPre : SepProp) (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64)
      (dqEk dqCk dqAddr : Dfrac) (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
      (counter : BitVec 32) (msgType : MessageType) (addrStr : List (BitVec 8))
      (pa sa pn sln panicStack sn : Nat)
      (hmj : rs.maxForwardJumps ≤ 25000) (hpn : CONSUME_MK_POOL_PHYS ≤ pn)
      (hsln : CONSUME_MK_POOL_SLOTS ≤ sln)
      (hsn : ratchetConsumeMkStackNeed gib2Raw panicStack ≤ sn)
      (hstk_ph : PANIC_HOOK_STACK ≤ panicStack)
      (hplP : ProtocolRatchetPanicPlacement pl) $hroB
      (hpanic : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
        CliPanicLocContracts onExit pl ctx (gib2Framed).Heap abortPre)
      $extraB* :
      let m := gib2Framed
      AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
        (ratchetConsumeMessageKeyAbortSpec F m.Heap m.Block abortPre sretPtr rsPtr theirEkPtr
          ckPtr addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr pa sa pn sln sn) :=
    have hmm := memmove_in_buf_of_deps hpl pdeps.runtimeCtx pdeps.memmoveCode pdeps.ndef_memcpy
    $callFn hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ heapFrame F abortPre
      sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr
      rs theirEk ck counter msgType addrStr pa sa pn sln panicStack sn hmj hpn hsln hsn hstk_ph
      hpl.core hplP halloc hcore hcrypto hsess hfind hcmk hmro $roArg pdeps.runtimeCtx pdeps.mallocCtx
      pdeps.maxLogOff pdeps.crypto pdeps.subtle_black_box_dalek_ok pdeps.memset_ok hmm hpanic
      $extraArgs* hpl.log_align hpl.log_bnd)

cmk_abort_loc_thm ratchet_consume_mk_abort_loc_pool_of_core_ctxs
  (hroC : ctx ⊢ ProtocolRatchetPanicCoreRoCtx pl)
  (hloc288 : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
    ∃ l c, (ctx ⊢ PanicLocationAt (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom.id)
      (str1_1_off4dAtom.bytes.take 52) l c) ∧
      panicBannerBytes (str1_1_off4dAtom.bytes.take 52) l c
        lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.bytes ∈ cliAbortStderrBanners)
  (hloc294 : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
    ∃ l c, (ctx ⊢ PanicLocationAt (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom.id)
      (str1_1_off4dAtom.bytes.take 52) l c) ∧
      panicBannerBytes (str1_1_off4dAtom.bytes.take 52) l c
        lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.bytes ∈ cliAbortStderrBanners)
  ratchet_consume_message_key_abort_loc_pool_core_sym_ok hroC hloc288 hloc294

cmk_abort_loc_thm ratchet_consume_mk_abort_loc_pool_of_ctxs
  (hroP : ctx ⊢ ProtocolRatchetPanicRoCtx pl)
  ratchet_consume_message_key_abort_loc_pool_sym_ok hroP

set_option hygiene false in
local macro "cmk_call" fn:ident "(" pre:ident* ")" "(" mid:ident* ")" "(" tail:ident* ")" : term => `(
  fun $pre* sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr
      rs theirEk ck counter msgType addrStr pa sa pn sln $mid* $tail* =>
    $fn hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ heapFrame F
      $pre* sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr
      rs theirEk ck counter msgType addrStr pa sa pn sln $mid*
      hpl.core halloc hcore hcrypto hsess hfind hcmk hmro pdeps.runtimeCtx pdeps.mallocCtx
      pdeps.maxLogOff pdeps.crypto pdeps.subtle_black_box_dalek_ok pdeps.memset_ok
      (memmove_in_buf_of_deps hpl pdeps.runtimeCtx pdeps.memmoveCode pdeps.ndef_memcpy)
      $tail* hpl.log_align hpl.log_bnd)

/-- Builds `ProtocolPoolAllocContracts` from individual `Protocol*Ctx` sub-contexts using
`ProtocolCodecsCoreCtx`, `ProtocolRatchetCoreCtx`, and focused mutable sub-contexts. -/
theorem protocolPoolAllocContracts_of_codecsCore
    (hpl : ProtocolFullPlacement pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hratCore : ctx ⊢ ProtocolRatchetCoreCtx pl) (hser : ctx ⊢ ProtocolSessionSerializeCtx pl)
    (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl) (hcmk : ctx ⊢ ProtocolConsumeMkCtx pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (pdeps : ProtocolPoolExtDeps onExit pl ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ heapFrame F Rep kyberDecaps) :
    ProtocolPoolAllocContracts onExit pl ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ heapFrame F :=
  { toProtocolPoolCodecContracts :=
      protocolPoolCodecContracts_of_core hpl hcore hcodecs hsess hratCore halloc hmro pdeps
    session_record_serialize_pool_ok := fun sretPtr recPtr dqRec prev curr pa sa cp cs hbnd hcp hcs =>
      session_record_serialize_pool_with_frame_ok hpl
        (Entails.trans hcodecs protocolCodecsCoreCtx_to_noTryFrom) hsess hser halloc pdeps
        sretPtr recPtr dqRec prev curr pa sa cp cs hbnd hcp hcs
    ratchet_consume_message_key_abort_pool_ok :=
      cmk_call ratchet_consume_message_key_abort_pool_sym_ok (abortPre) (panicStack sn hmj hpn hsln hsn) (hpanic)
    ratchet_consume_message_key_abort_loc_pool_ok :=
      ratchet_consume_mk_abort_loc_pool_of_ctxs hpl hcore hcrypto hsess hfind hcmk halloc hmro pdeps
    ratchet_consume_message_key_pool_ok :=
      cmk_call ratchet_consume_message_key_pool_sym_ok () (panicStack sn hdq hch hmj hpn hsln hsn) (hpanic)
    ratchet_consume_message_key_valid_pool_ok :=
      cmk_call ratchet_consume_message_key_valid_pool_sym_ok () (sn hdq hch hmj hv hpn hsln hsn) () }

theorem protocolPoolAllocContracts_holds
    (hpl : ProtocolFullPlacement pl) (hctx : ctx ⊢ ProtocolFullLoadedCtx pl)
    (hextRo : ctx ⊢ ProtocolExtRoCtx pl)
    (pdeps : ProtocolPoolExtDeps onExit pl ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ heapFrame F Rep kyberDecaps) :
    ProtocolPoolAllocContracts onExit pl ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ heapFrame F :=
  protocolPoolAllocContracts_of_codecsCore hpl
    (protocolFullLoadedCtx_to_core hctx) (protocolFullLoadedCtx_to_crypto hctx)
    (protocolFullLoadedCtx_to_codecsCore hctx) (protocolFullLoadedCtx_to_sessionCore hctx)
    (protocolFullLoadedCtx_to_ratchetCore hctx) (protocolFullLoadedCtx_to_sessionSerialize hctx)
    (protocolFullLoadedCtx_to_findRecvChain hctx) (protocolFullLoadedCtx_to_consumeMk hctx)
    (protocolFullLoadedCtx_to_allocDrop hctx) (protocolExtRoCtx_to_mergedRo hextRo) pdeps

end PoolTheorems

/-! ## 2. Top-Level `ProtocolSatisfiesFull` Bundle -/

/-- Complete `Protocol` subsystem contract bundle exposing all general `(m : MallocngIface onExit pl)`
contracts (`core`, `codecs`, `session`, `ratchetPqxdh`) together with `.gib2` pooled `mallocng`
contracts (`pool`). -/
structure ProtocolSatisfiesFull (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (Rep : EdPointRep)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)) : Prop where
  placement : ProtocolFullPlacement pl
  core : ProtocolCoreContracts onExit pl ctx m
  codecs : ProtocolCodecContracts onExit pl ctx m F
  session : ProtocolSessionContracts onExit pl ctx m
  ratchetPqxdh : ProtocolRatchetPqxdhContracts onExit pl ctx m F kyberDecaps spqrInitB2A
  pool :
    ∀ {hplM : MallocngPlacement pl}
      (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
      (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
      (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
      (heapFrame : SepProp),
      ProtocolPoolExtDeps onExit pl ctx hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        heapFrame F Rep kyberDecaps →
      ProtocolPoolAllocContracts onExit pl ctx hplM muslDeps auxvPtr pairs randPtr rand16
        secureByte γ heapFrame F

theorem protocolSatisfiesFull_holds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (F : ShaCompress) (Rep : EdPointRep)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (hpl : ProtocolFullPlacement pl) (hctx : ctx ⊢ ProtocolFullLoadedCtx pl)
    (hextRo : ctx ⊢ ProtocolExtRoCtx pl)
    (deps : ProtocolFullExtDeps onExit pl ctx m F Rep kyberDecaps spqrInitB2A) :
    ProtocolSatisfiesFull onExit pl ctx m F Rep kyberDecaps spqrInitB2A :=
  { placement := hpl
    core := protocolCoreContracts_holds hpl hctx hextRo deps
    codecs := protocolCodecContracts_holds hpl hctx hextRo deps
    session := protocolSessionContracts_holds hpl hctx hextRo deps
    ratchetPqxdh := protocolRatchetPqxdhContracts_holds hpl hctx hextRo deps
    pool := fun _ _ _ _ _ _ _ _ pdeps => protocolPoolAllocContracts_holds hpl hctx hextRo pdeps }

/-- Direct `.gib2` pooled projection when `m = mallocngWithFrame (mkMallocngIfaceGib2 ...) heapFrame`. -/
theorem ProtocolSatisfiesFull.poolGib2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {hplM : MallocngPlacement pl} {muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl}
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {γ : GName}
    {heapFrame : SepProp} {F : ShaCompress} {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (s : ProtocolSatisfiesFull onExit pl ctx gib2Framed F Rep kyberDecaps spqrInitB2A)
    (deps : ProtocolFullExtDeps onExit pl ctx gib2Framed F Rep kyberDecaps spqrInitB2A)
    (wireMod : WireSatisfiesModule pl) (wireCtx : ctx ⊢ WireLoadedCtx pl)
    (wire : ProtocolExtWire onExit pl ctx gib2Raw)
    (varintSlowCode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (realloc_shrink_ok : RdlReallocShrinkOk ctx gib2Raw)
    (crypto : ProtocolExtCrypto onExit pl ctx (fun _ _ => heapFrame) F Rep kyberDecaps) :
    ProtocolPoolAllocContracts onExit pl ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ heapFrame F :=
  s.pool muslDeps auxvPtr pairs randPtr rand16 secureByte γ heapFrame
    (ProtocolPoolExtDeps.ofFullDeps deps wireMod wireCtx wire varintSlowCode realloc_shrink_ok crypto)

end LibsignalBinary.Proofs.Protocol.BundleSpec
