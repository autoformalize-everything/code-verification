/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
public import LibsignalBinary.Proofs.Cli.Coins
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn
public import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps
public import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure
public import LibsignalBinary.Proofs.Cli.SpqrSend1a
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Cli.AutoCliEngine
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import LibsignalBinary.Proofs.Cli.SpqrSendPanic

/-!
# Parameterized `<OutgoingTripleRatchet>::encrypt::<Coins>` (`OtrEncryptMutant`)

Lifts ANY mutant `ChainKey::message_keys`, `ChainKey::next_chain_key`, or
`SignalMessage::new` contract through the unchanged `otrEncryptCoinsAtom`
(`876` bytes), serving all four Tier 1a `send` bugs: `Natural/Bug18`,
`Natural/Bug25`, `Historical/WrongSenderUks`, and
`Historical/WrongReceiverUks`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant

open Arm64 AtomSep CryptoGames.AES256 CryptoGames.CBC CryptoGames.HMAC
  CryptoGames.HKDF CryptoGames.LibsignalSession
  CryptoVerification.LibsignalProtoCodec
open CryptoGames.Ratchet (chainHmac chainKeySeed)
open Arm64.Process (ProcessOutcome)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1 (
  Error MlKem Send send sendPanicsB spqrDeps spqrHkdfWith spqrV1)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ChainKeyAt IdentityKeyAt KeyPairAt OptVecU8Own OutgoingTripleRatchetOwn
  PrivateKeyAt PublicKeyAt RustVecU8Own SignalMessageOwn SignalMessageResultOwn
  vecNoneNicheWord)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (
  AesHwStorageInv featuresAesStorageSym)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (
  aes256CbcEncryptSpec aes256CbcEncryptSpec_frameX16 aes256CbcEncryptSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement
open LibsignalBinary.Proofs.Cli.SpqrSendDefs
open LibsignalBinary.Proofs.Cli.SpqrSendOwn
open LibsignalBinary.Proofs.Cli.SpqrSend1a (
  chainKeyNextChainKeyPanicSpec chainKeyNextChainKeyPanicSpec_frameX16
  chainKeyNextChainKeyPanicSpec_frameX30 reaches_false_elim)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  coinsTapePad spqrSendTapeAfter step_atom_call26_enter)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendBudgets MessageKeyGeneratorOwn MessageKeysAt OtrValidAddrs
  SpqrSendMlKemOk allocFmtFormatInnerErrSpec messageKeyGenGenerateKeysCallSpec
  spqrSendCoinsSpec spqrSendNextPtrAfter)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptLayout
open LibsignalBinary.Generated.Cli (
  lanon_0e93aae8a0e82aa84a1b3de7af9ca450_81Atom str1_1_off567Atom)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (leBytes64_word64_exact)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (spqrSend_fmt_bounded)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)

/-! ## 0. Parameterized Mutant Operations & Callee Contracts -/

/-- Parameterized operations for `<OutgoingTripleRatchet>::encrypt::<Coins>`. -/
structure OtrMutOps (F : ShaCompress) where
  ckMessageKeys : ChainKey → MessageKeyGenerator := fun ck => ck.messageKeys F
  ckNextChainKey : ChainKey → ChainKey := fun ck =>
    ⟨bytesToKey32 (chainHmac F ck.key chainKeySeed), ck.index + 1⟩
  smNew : BitVec 8 → BitVec 256 → Option (List (BitVec 8)) → PublicKey →
      BitVec 32 → BitVec 32 → List (BitVec 8) → IdentityKey → IdentityKey →
      List (BitVec 8) → SignalMessage × Option (List (BitVec 8)) :=
    fun ver macKey addrs rk ctr pctr ct lik rik pq =>
      (SignalMessage.new F protoSignalCodec ver macKey addrs rk ctr pctr ct
        lik rik pq, addrs)
  smDom : BitVec 8 → BitVec 256 → Option (List (BitVec 8)) → PublicKey →
      BitVec 32 → BitVec 32 → List (BitVec 8) → IdentityKey → IdentityKey →
      List (BitVec 8) → Prop :=
    fun _ _ _ _ _ _ _ _ _ _ => True

/-- Parameterized pure evaluator matching `OtrMutOps`. -/
def otrEncryptPureOf {F : ShaCompress} (ops : OtrMutOps F) (K : MlKem)
    (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (ptext : List (BitVec 8)) (serializedAddrs : Option (List (BitVec 8)))
    (paddedTape : List (BitVec 8)) :
    Except SignalProtocolError
      ((SignalMessage × Option (List (BitVec 8))) ×
        OutgoingTripleRatchet (List (BitVec 8))) :=
  match (spqrV1 F K).send otr.pqrState paddedTape with
  | Option.none => .error .invalidState
  | Option.some (newPqrState, pqrKey, pqrMsg) =>
    let mks := (ops.ckMessageKeys otr.senderChainKey).generateKeys F pqrKey
    let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
    let smPair := ops.smNew otr.sessionVersion mks.macKey serializedAddrs
      otr.senderRatchetKey.publicKey otr.senderChainKey.index
      otr.previousCounter ctext otr.localIdentityKey otr.remoteIdentityKey pqrMsg
    let nextCk := ops.ckNextChainKey otr.senderChainKey
    .ok (smPair, { otr with senderChainKey := nextCk, pqrState := newPqrState })

/-- Parameterized `ChainKey::message_keys` `AbiSpec`. -/
def chainKeyMessageKeysCallSpecOf (ckMsgKeys : ChainKey → MessageKeyGenerator)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ckPtr ∧ rb.x8 = sretPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      mallocPhysCost 32 ≤ physAvail ∧ mallocSlotsCost 32 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x58 ∗ ChainKeyAt ckPtr dqCk ck ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - mallocPhysCost 32 ≤ physAfter ∧
        slotsAvail - mallocSlotsCost 32 ≤ slotsAfter⌝ ∗
      MessageKeyGeneratorOwn block sretPtr .full (ckMsgKeys ck) ∗
      ChainKeyAt ckPtr dqCk ck ∗ heap physAfter slotsAfter

#derive_abi_frames chainKeyMessageKeysCallSpecOf

/-- Parameterized `ChainKey::next_chain_key` `AbiSpec`. -/
def chainKeyNextChainKeyCallSpecOf (ckNext : ChainKey → ChainKey)
    (heap : Nat → Nat → SepProp)
    (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
    (pa sa stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ckPtr ∧ rb.x8 = sretPtr ∧
      ck.index ≠ BitVec.allOnes 32 ∧ sretPtr.toNat + 36 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 36 ∗ ChainKeyAt ckPtr dqCk ck ∗ heap pa sa
  post := fun _ _ =>
    ChainKeyAt sretPtr .full (ckNext ck) ∗ ChainKeyAt ckPtr dqCk ck ∗ heap pa sa

#derive_abi_frames chainKeyNextChainKeyCallSpecOf

/-- Parameterized `SignalMessage::new` `AbiSpec`. -/
def signalMessageNewCallSpecOf
    (smNew : BitVec 8 → BitVec 256 → Option (List (BitVec 8)) → PublicKey →
      BitVec 32 → BitVec 32 → List (BitVec 8) → IdentityKey → IdentityKey →
      List (BitVec 8) → SignalMessage × Option (List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
      pqMsgPtr sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let stackArgsBytes :=
      leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ct.length) ++
      leBytes64 localIkPtr ++ leBytes64 remoteIkPtr ++
      leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length)
    ⌜rb.x0 = ver.zeroExtend 64 ∧
      rb.x1 = macKeyPtr ∧ rb.x2 = 32#64 ∧
      rb.x3 = localAddrOptPtr ∧ rb.x4 = remoteAddrPtr ∧
      rb.x5 = srkPtr ∧
      rb.x6.truncate 32 = counter ∧ rb.x7.truncate 32 = prevCounter ∧
      rb.x8 = sretPtr ∧
      rb.sp.toNat + 0x30 ≤ 2 ^ 64 ∧
      macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧
      ctPtr.toNat + ct.length ≤ 2 ^ 64 ∧
      pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
      ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 120 ∗ ptsTo rb.sp .full stackArgsBytes ∗
    ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
    PublicKeyAt srkPtr dqSrk srk ∗ ptsTo ctPtr dqCt ct ∗
    IdentityKeyAt localIkPtr dqLik localIk ∗
    IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
    ptsTo pqMsgPtr dqPq pqMsg ∗ addrOwn ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    let stackArgsBytes :=
      leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ct.length) ++
      leBytes64 localIkPtr ++ leBytes64 remoteIkPtr ++
      leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length)
    let smPair := smNew ver macKey serializedAddrs srk counter prevCounter ct
      localIk remoteIk pqMsg
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤
        slotsAfter⌝ ∗
      SignalMessageResultOwn block sretPtr .full (.ok smPair) ∗
      ptsTo rb.sp .full stackArgsBytes ∗
      ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
      PublicKeyAt srkPtr dqSrk srk ∗ ptsTo ctPtr dqCt ct ∗
      IdentityKeyAt localIkPtr dqLik localIk ∗
      IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
      ptsTo pqMsgPtr dqPq pqMsg ∗ addrOwn ∗ heap physAfter slotsAfter

#derive_abi_frames signalMessageNewCallSpecOf

/-- Minimal callee contract bundle for `otrEncryptCoinsAtom` parameterized by
`OtrMutOps F`. -/
structure CliSpqrSendMutExtDeps (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) (ops : OtrMutOps F) : Prop where
  runtime : RuntimeSatisfiesModule pl
  ck_message_keys_ok : ∀ ckPtr sretPtr dqCk ck pa sa,
    AbiCallOk onExit (pl.symAddr chainKeyMessageKeysSym) ctx
      (chainKeyMessageKeysCallSpecOf ops.ckMessageKeys m.Heap m.Block ckPtr
        sretPtr dqCk ck pa sa B.ckMessageKeysStack)
  mkg_generate_keys_ok : ∀ mkgPtr optKeyPtr sretPtr mkg salt pa sa,
    AbiCallOk onExit (pl.symAddr messageKeyGenGenerateKeysSym) ctx
      (messageKeyGenGenerateKeysCallSpec F m.Heap m.Block mkgPtr optKeyPtr
        sretPtr mkg salt pa sa B.mkgGenerateKeysStack)
  ck_next_chain_key_ok : ∀ ckPtr sretPtr dqCk ck pa sa,
    AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
      (chainKeyNextChainKeyCallSpecOf ops.ckNextChainKey m.Heap ckPtr sretPtr
        dqCk ck pa sa B.ckNextChainKeyStack)
  signal_message_new_ok :
    ∀ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
      remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq
      ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg
      localIk remoteIk pa sa,
      OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs
        addrOwn →
      ops.smDom ver macKey serializedAddrs srk counter prevCounter ct
        localIk remoteIk pqMsg →
      AbiCallOk onExit (pl.symAddr signalMessageNewSym) ctx
        (signalMessageNewCallSpecOf ops.smNew m.Heap m.Block macKeyPtr
          localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
          pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
          addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk
          remoteIk pa sa (B.signalMsgNewPhys ct.length pqMsg.length)
          (B.signalMsgNewSlots ct.length pqMsg.length) B.signalMsgNewStack)
  aes256_cbc_encrypt_ok : ∀ sretPtr ptPtr keyPtr ivPtr dqPt dqK dqIv
      pt key iv pa sa,
    AbiCallOk onExit (pl.symAddr aes256CbcEncryptSym) ctx
      (aes256CbcEncryptSpec pl m.Heap m.Block sretPtr ptPtr keyPtr ivPtr
        dqPt dqK dqIv pt key iv MAX_MALLOC_REQ pa sa m.mallocStackNeed
        B.aesInitStack)
  fmt_inner_err_ok : ∀ piecesPtr argsPtr errPtr sretPtr dqErr err pa sa,
    piecesPtr = pl.atomAddr str1_1_off567Atom.id →
    (match err with
     | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576
     | _ => True) →
    AbiCallOk onExit (pl.symAddr allocFormatInnerSym) ctx
      (allocFmtFormatInnerErrSpec pl m.Heap m.Block piecesPtr argsPtr errPtr
        sretPtr dqErr err pa sa B.fmtInnerPhys B.fmtInnerSlots B.fmtInnerStack)

/-- Constant entry parameters shared across `otr_encrypt_mutant_{ok,panic}` and
all internal CPS stages. -/
structure OtrEntry (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) (ops : OtrMutOps F) where
  hpl : CliSpqrSendPlacement pl
  hctx : ctx ⊢ CliSpqrSendLoadedCtx pl
  hext : CliSpqrSendMutExtDeps onExit pl ctx m F K B ops
  rb0 : MachineRegs
  sretPtr : BitVec 64
  selfPtr : BitVec 64
  ptPtr : BitVec 64
  localAddrOptPtr : BitVec 64
  remoteAddrPtr : BitVec 64
  nextPtr : BitVec 64
  dqPt : Dfrac
  dqTape : Dfrac
  otr : OutgoingTripleRatchet (List (BitVec 8))
  ptext : List (BitVec 8)
  addrOwn : SepProp
  serializedAddrs : Option (List (BitVec 8))
  tape : List (BitVec 8)
  physAvail : Nat
  slotsAvail : Nat
  sendPhysNeed : Nat
  sendSlotsNeed : Nat
  sendStackNeed : Nat
  cap : Nat
  haddr : OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn
  hsp : rb0.sp.toNat % 16 = 0
  hcap : otrEncryptStackNeed B m sendStackNeed ≤ cap
  hx0 : rb0.x0 = sretPtr
  hx1 : rb0.x1 = selfPtr
  hx2 : rb0.x2 = ptPtr
  hx3 : rb0.x3 = BitVec.ofNat 64 ptext.length
  hx4 : rb0.x4 = localAddrOptPtr
  hx5 : rb0.x5 = remoteAddrPtr
  hself_al : selfPtr.toNat % 8 = 0
  hself_bnd : selfPtr.toNat + 200 ≤ 2 ^ 64
  hpt_bnd : ptPtr.toNat + ptext.length < 2 ^ 64
  hpt_len : ptext.length < 2 ^ 30
  hpqr_len : otr.pqrState.length ≤ 300000
  htight : TopStateTight F K otr.pqrState
  hterm : SpqrSendSampleNttTerminates F otr.pqrState (coinsTapePad tape)
  hpa : otrEncryptPhysNeed B sendPhysNeed ptext.length ≤ physAvail
  hsa : otrEncryptSlotsNeed B sendSlotsNeed ptext.length ≤ slotsAvail

abbrev OtrSmDomOf {F : ShaCompress} (ops : OtrMutOps F) (K : MlKem)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (ptext : List (BitVec 8))
    (serializedAddrs : Option (List (BitVec 8))) (tape : List (BitVec 8)) : Prop :=
  ∀ (s : Send) pqrKey,
    (spqrV1 F K).send otr.pqrState (coinsTapePad tape) = some (s.state, pqrKey, s.msg) →
    let mks := (ops.ckMessageKeys otr.senderChainKey).generateKeys F pqrKey
    let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv ptext
    ops.smDom otr.sessionVersion mks.macKey serializedAddrs
      otr.senderRatchetKey.publicKey otr.senderChainKey.index
      otr.previousCounter ctext otr.localIdentityKey otr.remoteIdentityKey s.msg

attribute [local simp]
  aes256CbcEncryptSpec_frameX16 aes256CbcEncryptSpec_frameX30
  chainKeyMessageKeysCallSpecOf_frameX16 chainKeyMessageKeysCallSpecOf_frameX30
  chainKeyNextChainKeyCallSpecOf_frameX16 chainKeyNextChainKeyCallSpecOf_frameX30
  signalMessageNewCallSpecOf_frameX16 signalMessageNewCallSpecOf_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  chainKeyNextChainKeyPanicSpec_frameX16 chainKeyNextChainKeyPanicSpec_frameX30

attribute [local irreducible]
  SimdCalleeSavedPreserved SpqrOnceStorageInv
  maxOverSpqrMsgLen ChainKey.messageKeys MessageKeyGenerator.generateKeys
  aesCbcEncrypt SignalMessage.new

/-! ## 1. Pure Byte-Slice, Sep-Logic & Bundled Stage-State Helpers -/

section PrivateSteps

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx Frame : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
  {m : MallocngIface onExit pl}
  {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets} {ops : OtrMutOps F}

private abbrev otrOutLen (pt : List (BitVec 8)) : Nat := (pt.length / 16 + 1) * 16

private abbrev otrMks (ops : OtrMutOps F)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (pqrKey : Salt) :=
  (ops.ckMessageKeys otr.senderChainKey).generateKeys F pqrKey

private abbrev otrCtext (ops : OtrMutOps F)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (pqrKey : Salt)
    (pt : List (BitVec 8)) :=
  aesCbcEncrypt aes256Enc (otrMks ops otr pqrKey).cipherKey
    (otrMks ops otr pqrKey).iv pt

private abbrev otrSmPair (ops : OtrMutOps F)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (pqrKey : Salt)
    (pt : List (BitVec 8)) (sa : Option (List (BitVec 8))) (s : Send) :=
  ops.smNew otr.sessionVersion (otrMks ops otr pqrKey).macKey sa
    otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter
    (otrCtext ops otr pqrKey pt) otr.localIdentityKey otr.remoteIdentityKey s.msg

private abbrev otrVecBack (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp else
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
    block ptr cap

private abbrev otrSavedRegs (rb0 : MachineRegs) (sp1 : BitVec 64) : SepProp :=
  ptsTo sp1 .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp1 + 16#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (sp1 + 32#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (sp1 + 48#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (sp1 + 64#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (sp1 + 80#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

private abbrev otrSelfFields (selfPtr : BitVec 64)
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (ck : ChainKey) : SepProp :=
  KeyPairAt (selfPtr + 0x18#64) .full otr.senderRatchetKey ∗
  IdentityKeyAt (selfPtr + 0x58#64) .full otr.localIdentityKey ∗
  IdentityKeyAt (selfPtr + 0x78#64) .full otr.remoteIdentityKey ∗
  ChainKeyAt (selfPtr + 0x98#64) .full ck ∗
  ptsToU32 (selfPtr + 0xbc#64) .full otr.previousCounter ∗
  ptsToU8 (selfPtr + 0xc0#64) .full otr.sessionVersion

private abbrev OtrEntry.sp1 (e : OtrEntry onExit pl ctx m F K B ops) : BitVec 64 :=
  e.rb0.sp - 96#64

private abbrev OtrEntry.sp (e : OtrEntry onExit pl ctx m F K B ops) : BitVec 64 :=
  e.sp1 - 544#64

private abbrev OtrEntry.rem (e : OtrEntry onExit pl ctx m F K B ops) : Nat :=
  e.cap - 96 - 544

private abbrev OtrEntry.coinsAfter (e : OtrEntry onExit pl ctx m F K B ops) :
    SepProp :=
  CoinsState pl e.dqTape (spqrSendNextPtrAfter F K e.nextPtr e.otr.pqrState e.tape)
    (spqrSendTapeAfter F K e.otr.pqrState e.tape)

/-- Successful `spqr::send` output bundle shared across stages `0x054..0x350`. -/
private structure OtrSendOk where
  s : Send
  pqrKey : Salt
  stCap : Nat
  stPtr : BitVec 64
  hskey : s.key = pqrKey.map List.Vector.toList
  hmsg_len : s.msg.length ≤ 64
  hst_le : s.state.length ≤ stCap
  hst_lt63 : stCap < 2 ^ 63
  hst_ne : stPtr ≠ 0#64
  hst_bnd : stPtr.toNat + stCap ≤ 2 ^ 64

/-- Ciphertext and SPQR message buffer pointers produced by Stage A1. -/
private structure OtrBufs (msgLen : Nat) where
  outPtr : BitVec 64
  msgPtr : BitVec 64
  msgCap : Nat
  hout_ne : outPtr ≠ 0#64
  hmsg_ne : msgPtr ≠ 0#64
  hmsg_le : msgLen ≤ msgCap
  hmsg_lt63 : msgCap < 2 ^ 63
  hmsg_bnd : msgPtr.toNat + msgCap ≤ 2 ^ 64

/-- Seven 16-byte chunks and capacity unpacked from `SignalMessageOwn`. -/
private structure SmChunks where
  cap : Nat
  c0 : List (BitVec 8)
  c1 : List (BitVec 8)
  c2 : List (BitVec 8)
  c3 : List (BitVec 8)
  c4 : List (BitVec 8)
  c5 : List (BitVec 8)
  c6 : List (BitVec 8)
  h0 : c0.length = 16
  h1 : c1.length = 16
  h2 : c2.length = 16
  h3 : c3.length = 16
  h4 : c4.length = 16
  h5 : c5.length = 16
  h6 : c6.length = 16

private abbrev otrSmStageSlots (sp : BitVec 64) (c : SmChunks) : SepProp :=
  ptsTo (sp + 0x180#64) .full (c.c3 ++ c.c4) ∗
  ptsTo (sp + 0x1a0#64) .full (c.c5 ++ c.c6) ∗
  ptsTo (sp + 0x1c0#64) .full (c.c0 ++ c.c1) ∗
  ptsTo (sp + 0x1e0#64) .full c.c2 ∗ ptsToUninit (sp + 0x1f0#64) 0x30

private abbrev otrSmBackings (block : BitVec 64 → Nat → SepProp)
    (smPair : SignalMessage × Option (List (BitVec 8))) (c : SmChunks) : SepProp :=
  SignalMessageBackings block smPair.1 smPair.2 c.cap
    c.c0 c.c1 c.c2 c.c3 c.c4 c.c5 c.c6

private abbrev otrErrSlots (sp remoteAddrPtr : BitVec 64) (err : Error)
    (tail40 : List (BitVec 8)) : SepProp :=
  ptsToUninit sp 0x50 ∗ ptsToU64 (sp + 0x50#64) .full remoteAddrPtr ∗
  ptsToUninit (sp + 0x58#64) 0x90 ∗
  ptsToU64 (sp + 0xe8#64) .full vecNoneNicheWord ∗
  SpqrErrorOwn (sp + 0xf0#64) .full err ∗
  ptsTo (sp + 0x108#64) .full tail40 ∗ ptsToUninit (sp + 0x130#64) 0xf0

private abbrev otrFrame054 (e : OtrEntry onExit pl ctx m F K B ops)
    (ok : OtrSendOk) : SepProp :=
  ptsToUninit e.sp 0x50 ∗ ptsToUninit (e.sp + 0x58#64) 0x90 ∗
  ptsToU64 (e.sp + 0xe8#64) .full (BitVec.ofNat 64 ok.stCap) ∗
  ptsToU64 (e.sp + 0xf0#64) .full ok.stPtr ∗
  ptsToU64 (e.sp + 0xf8#64) .full (BitVec.ofNat 64 ok.s.state.length) ∗
  RustVecU8Own m.Block (e.sp + 0x100#64) .full ok.s.msg ∗
  OptVecU8Own m.Block (e.sp + 0x118#64) .full ok.s.key ∗
  ptsToUninit (e.sp + 0x130#64) 0xf0

private abbrev otrFrame0c4 (e : OtrEntry onExit pl ctx m F K B ops)
    (ok : OtrSendOk) (b : OtrBufs ok.s.msg.length) : SepProp :=
  let mks := otrMks ops e.otr ok.pqrKey
  let outLen := otrOutLen e.ptext; let ctext := otrCtext ops e.otr ok.pqrKey e.ptext
  ptsToUninit e.sp 0x30 ∗
  ptsTo (e.sp + 0x30#64) .full
    (leBytes64 (BitVec.ofNat 64 ok.s.state.length) ++ leBytes64 ok.stPtr) ∗
  ptsToU64 (e.sp + 0x40#64) .full (BitVec.ofNat 64 ok.stCap) ∗
  ptsToU64 (e.sp + 0x48#64) .full (BitVec.ofNat 64 b.msgCap) ∗
  ptsTo (e.sp + 0x58#64) .full (keyToBytes32 mks.cipherKey) ∗
  ptsTo (e.sp + 0x78#64) .full (keyToBytes32 mks.macKey) ∗
  ptsTo (e.sp + 0x98#64) .full (blockToBytesLE mks.iv) ∗
  ptsToU32 (e.sp + 0xa8#64) .full mks.counter ∗ ptsToUninit (e.sp + 0xac#64) 4 ∗
  ptsToU64 (e.sp + 0xb0#64) .full (BitVec.ofNat 64 outLen) ∗
  ptsTo (e.sp + 0xb8#64) .full
    (leBytes64 b.outPtr ++ leBytes64 (BitVec.ofNat 64 outLen)) ∗
  ptsToUninit (e.sp + 0xc8#64) 344 ∗
  ptsTo b.outPtr .full ctext ∗ m.Block b.outPtr outLen ∗
  ptsTo b.msgPtr .full ok.s.msg

private abbrev otrFrame15c (e : OtrEntry onExit pl ctx m F K B ops)
    (ok : OtrSendOk) (b : OtrBufs ok.s.msg.length) (c : SmChunks) : SepProp :=
  let mks := otrMks ops e.otr ok.pqrKey
  let outLen := otrOutLen e.ptext; let ctext := otrCtext ops e.otr ok.pqrKey e.ptext
  let smPair := otrSmPair ops e.otr ok.pqrKey e.ptext e.serializedAddrs ok.s
  ptsTo e.sp .full
    (leBytes64 b.outPtr ++ leBytes64 (BitVec.ofNat 64 ctext.length) ++
      leBytes64 (e.selfPtr + 0x58#64) ++ leBytes64 (e.selfPtr + 0x78#64) ++
      leBytes64 b.msgPtr ++ leBytes64 (BitVec.ofNat 64 ok.s.msg.length)) ∗
  ptsTo (e.sp + 0x30#64) .full
    (leBytes64 (BitVec.ofNat 64 ok.s.state.length) ++ leBytes64 ok.stPtr) ∗
  ptsToU64 (e.sp + 0x40#64) .full (BitVec.ofNat 64 ok.stCap) ∗
  ptsToU64 (e.sp + 0x48#64) .full (BitVec.ofNat 64 b.msgCap) ∗
  ptsToU64 (e.sp + 0x50#64) .full e.remoteAddrPtr ∗
  ptsTo (e.sp + 0x58#64) .full (keyToBytes32 mks.cipherKey) ∗
  ptsTo (e.sp + 0x78#64) .full (keyToBytes32 mks.macKey) ∗
  ptsTo (e.sp + 0x98#64) .full (blockToBytesLE mks.iv) ∗
  ptsToU32 (e.sp + 0xa8#64) .full mks.counter ∗ ptsToUninit (e.sp + 0xac#64) 4 ∗
  ptsTo (e.sp + 0xb0#64) .full
    (leBytes128 (word128OfBytesLE c.c0 0) ++ leBytes128 (word128OfBytesLE c.c1 0)) ∗
  ptsTo (e.sp + 0xd0#64) .full (leBytes128 (word128OfBytesLE c.c2 0)) ∗
  ptsToUninit (e.sp + 0xe0#64) 8 ∗ ptsToUninit (e.sp + 0xe8#64) 120 ∗
  PublicKeyAt (e.sp + 0x160#64) .full e.otr.senderRatchetKey.publicKey ∗
  otrSmStageSlots e.sp c ∗ otrSmBackings m.Block smPair c ∗
  ptsTo b.outPtr .full ctext ∗ m.Block b.outPtr outLen ∗
  ptsTo b.msgPtr .full ok.s.msg

private abbrev otrRegs054 (e : OtrEntry onExit pl ctx m F K B ops)
    (stCap : Nat) (rb : MachineRegs) : Prop :=
  rb = { rb with
    sp := e.sp, x29 := e.sp1, x8 := BitVec.ofNat 64 stCap, x19 := e.sretPtr,
    x23 := e.sp + 0xe8#64, x24 := e.selfPtr, x25 := BitVec.ofNat 64 e.ptext.length,
    x26 := e.ptPtr, x27 := e.remoteAddrPtr, x28 := e.localAddrOptPtr }

private abbrev otrRegs0c4 (e : OtrEntry onExit pl ctx m F K B ops)
    (msgPtr : BitVec 64) (msgLen : Nat) (rb : MachineRegs) : Prop :=
  rb = { rb with
    sp := e.sp, x29 := e.sp1, x19 := e.sretPtr, x20 := e.sp + 0x58#64,
    x21 := msgPtr, x22 := BitVec.ofNat 64 msgLen, x23 := e.sp + 0xe8#64,
    x24 := e.selfPtr, x25 := BitVec.ofNat 64 (otrOutLen e.ptext),
    x27 := e.remoteAddrPtr, x28 := e.localAddrOptPtr }

private abbrev otrRegs15c (e : OtrEntry onExit pl ctx m F K B ops)
    (outPtr msgPtr : BitVec 64) (smCap : Nat) (rb : MachineRegs) : Prop :=
  rb = { rb with
    sp := e.sp, x29 := e.sp1, x8 := e.sp + 0xe8#64, x0 := e.selfPtr + 0x98#64,
    x19 := e.sretPtr, x21 := msgPtr, x23 := e.sp + 0xe8#64, x24 := e.selfPtr,
    x25 := BitVec.ofNat 64 (otrOutLen e.ptext), x26 := outPtr,
    x27 := BitVec.ofNat 64 smCap }

private abbrev otrRegs188 (e : OtrEntry onExit pl ctx m F K B ops)
    (outPtr msgPtr : BitVec 64) (smCap : Nat) (rb : MachineRegs) : Prop :=
  rb = { rb with
    sp := e.sp, x29 := e.sp1, x19 := e.sretPtr, x21 := msgPtr,
    x24 := e.selfPtr, x25 := BitVec.ofNat 64 (otrOutLen e.ptext),
    x26 := outPtr, x27 := BitVec.ofNat 64 smCap }

private abbrev otrRemStackBounds (m : MallocngIface onExit pl)
    (B : CliSpqrSendBudgets) (rem : Nat) : Prop :=
  B.ckMessageKeysStack ≤ rem ∧ B.mkgGenerateKeysStack ≤ rem ∧
  4336 + Nat.max 256 (Nat.max m.mallocStackNeed B.aesInitStack) ≤ rem ∧
  B.signalMsgNewStack ≤ rem ∧ B.ckNextChainKeyStack ≤ rem ∧
  m.freeStackNeed ≤ rem ∧ B.fmtInnerStack ≤ rem

private theorem otr_stack_bounds_of_cap {sendStackNeed cap : Nat}
    (hcap : otrEncryptStackNeed B m sendStackNeed ≤ cap) :
    640 ≤ cap ∧ sendStackNeed ≤ cap - 96 - 544 ∧
    otrRemStackBounds m B (cap - 96 - 544) := by
  unfold otrEncryptStackNeed at hcap; unfold otrRemStackBounds
  simp only [Nat.max_eq_max] at hcap ⊢; omega

private theorem otr_sp_facts (e : OtrEntry onExit pl ctx m F K B ops)
    (hsp_cap : e.cap ≤ e.rb0.sp.toNat) :
    640 ≤ e.cap ∧ 96 ≤ e.rb0.sp.toNat ∧ e.sp1.toNat % 16 = 0 ∧
    544 ≤ e.sp1.toNat ∧ e.sp.toNat % 16 = 0 ∧
    otrRemStackBounds m B e.rem := by
  obtain ⟨h640, _, hrem⟩ := otr_stack_bounds_of_cap e.hcap; have := e.hsp
  exact ⟨h640, by omega, by bv_omega, by bv_omega, by bv_omega, hrem⟩

private theorem otr_phys_bounds {sendPhysNeed ptLen physAvail pa1 : Nat}
    (hpa : otrEncryptPhysNeed B sendPhysNeed ptLen ≤ physAvail)
    (hpa1 : physAvail - sendPhysNeed ≤ pa1) :
    sendPhysNeed ≤ physAvail ∧ B.fmtInnerPhys ≤ pa1 ∧
    mallocPhysCost 32 + mallocPhysCost ((ptLen / 16 + 1) * 16) +
      maxOverSpqrMsgLen (B.signalMsgNewPhys ((ptLen / 16 + 1) * 16)) ≤ pa1 := by
  unfold otrEncryptPhysNeed at hpa; simp only [Nat.max_eq_max] at hpa; omega

private theorem otr_slots_bounds {sendSlotsNeed ptLen slotsAvail sa1 : Nat}
    (hsa : otrEncryptSlotsNeed B sendSlotsNeed ptLen ≤ slotsAvail)
    (hsa1 : slotsAvail - sendSlotsNeed ≤ sa1) :
    sendSlotsNeed ≤ slotsAvail ∧ B.fmtInnerSlots ≤ sa1 ∧
    mallocSlotsCost 32 + mallocSlotsCost ((ptLen / 16 + 1) * 16) +
      maxOverSpqrMsgLen (B.signalMsgNewSlots ((ptLen / 16 + 1) * 16)) ≤ sa1 := by
  unfold otrEncryptSlotsNeed at hsa; simp only [Nat.max_eq_max] at hsa; omega

omit [SepPersistent ctx] in
private theorem ctx_otr_encrypt_code (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded otrEncryptCoinsAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

private theorem leBytes128_exact {xs : List (BitVec 8)} (h : xs.length = 16) :
    leBytes128 (word128OfBytesLE xs 0) = xs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

private theorem leBytes128_pair_32 {xs : List (BitVec 8)} (h : xs.length = 32) :
    leBytes128 (word128OfBytesLE xs 0) ++
      leBytes128 (word128OfBytesLE xs 16) = xs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    show (xs.drop 16).take 16 = xs.drop 16 from List.take_of_length_le (by simp [h]),
    List.take_append_drop]

private theorem leBytes128_readSlice_pair_32 {xs : List (BitVec 8)}
    (h : xs.length = 32) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xs 0 16) 0) ++
      leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice xs 16 16) 0) = xs := by
  unfold AtomSep.Pure.readSlice
  rw [List.drop_zero, leBytes128_exact (by simp [h]),
    show (xs.drop 16).take 16 = xs.drop 16 from List.take_of_length_le (by simp [h]),
    leBytes128_exact (by simp [h]), List.take_append_drop]

private theorem leBytes128_app_l {a b : List (BitVec 8)} (ha : a.length = 16) :
    leBytes128 (word128OfBytesLE (a ++ b) 0) = a := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [ha]), List.drop_zero,
    List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem leBytes128_app_r {a b : List (BitVec 8)}
    (ha : a.length = 16) (hb : b.length = 16) :
    leBytes128 (word128OfBytesLE (a ++ b) 16) = b := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [ha, hb]),
    List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    ha, Nat.sub_self, List.drop_zero, List.take_of_length_le (by omega)]

private theorem readSlice_16 {a : List (BitVec 8)} (ha : a.length = 16) :
    AtomSep.Pure.readSlice a 0 16 = a := by simp [AtomSep.Pure.readSlice, ha]

private theorem readSlice_32 {a b : List (BitVec 8)}
    (ha : a.length = 16) (hb : b.length = 16) :
    AtomSep.Pure.readSlice (a ++ b) 0 32 = a ++ b := by
  simp [AtomSep.Pure.readSlice, ha, hb]

private theorem merge_u64_pair (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsTo p .full (leBytes64 a ++ leBytes64 b) := by
  have h := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
  rw [show (leBytes64 a).length = 8 by simp] at h; exact h.symm

private theorem merge_u32_pair (p : BitVec 64) (a b : BitVec 32) :
    (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b) =
      ptsTo p .full (leBytes32 a ++ leBytes32 b) := by
  have h := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes32 a) (bs2 := leBytes32 b) (by simp)
  rw [show (leBytes32 a).length = 4 by simp] at h; exact h.symm

private theorem merge_3x16 (p : BitVec 64) (a b c : List (BitVec 8))
    (ha : a.length = 16) (hb : b.length = 16) (hc : c.length = 16) :
    (ptsTo p .full a ∗ ptsTo (p + 0x10#64) .full b ∗ ptsTo (p + 0x20#64) .full c) =
      ptsTo p .full (a ++ b ++ c) := by
  have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := a) (bs2 := b) (by omega)
  have h2 := ptsTo_append (addr := p) (dq := .full) (bs1 := a ++ b) (bs2 := c)
    (by simp [ha, hb, hc])
  rw [ha, show BitVec.ofNat 64 16 = 0x10#64 from rfl] at h1
  rw [show (a ++ b).length = 32 by simp [ha, hb],
    show BitVec.ofNat 64 32 = 0x20#64 from rfl] at h2
  rw [← sepConj_assoc, ← h1, ← h2]

private theorem split_32_16 (p : BitVec 64) (bs : List (BitVec 8))
    (h : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) := by
  conv_lhs => rw [← List.take_append_drop 16 bs]
  have ha := ptsTo_append (addr := p) (dq := .full)
    (bs1 := bs.take 16) (bs2 := bs.drop 16) (by simp [h])
  rwa [show (bs.take 16).length = 16 by simp [h]] at ha

private theorem pack_rustVecU8 (block : BitVec 64 → Nat → SepProp)
    (hdrPtr ptr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap)
    (hlt : cap < 2 ^ 63) (hne : ptr ≠ 0#64) (hbnd : ptr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) .full ptr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      otrVecBack block ptr cap bs) ⊢
      RustVecU8Own block hdrPtr .full bs := by
  unfold RustVecU8Own; simp only [↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ ptr)
  exact pure_sepConj_intro_left ⟨hhdr, hle, hlt, hne, hbnd⟩ Entails.rfl

private theorem reaches_pull_ent {pc : BitVec 64} {P Q Q' R : SepProp}
    (hpull : P ⊢ Q ∗ R) (h : Q ⊢ Q')
    (hk : Reaches onExit pc (Q' ∗ R) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hpull (sepConj_mono_left R h)) hk

set_option hygiene false in
local macro "forget_pts" addr:term "," sz:term "," hlen:term : tactic =>
  `(tactic| refine reaches_forget_ptsTo $addr $sz (by sep_frame; exact Entails.rfl) $hlen ?_)

set_option hygiene false in
local macro "merge_uninit" base:term "," off:term "," sz:term : tactic =>
  `(tactic| refine reaches_merge_uninit $base $off $sz (by decide)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)

set_option hygiene false in
local macro "forget_merge" base:term "," off:term "," sz:term "," hlen:term : tactic =>
  `(tactic| (
    refine reaches_forget_ptsTo ($base + BitVec.ofNat 64 $off) $sz
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) $hlen ?_
    merge_uninit $base, $off, $sz))

private theorem otr_repack_self (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (pad7 : List (BitVec 8)) (hbnd : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (hpad : pad7.length = 7) :
    (RustVecU8Own block selfPtr .full otr.pqrState ∗
      otrSelfFields selfPtr otr otr.senderChainKey ∗
      ptsTo (selfPtr + 0xc1#64) .full pad7) ⊢
      OutgoingTripleRatchetOwn block selfPtr .full otr := by
  unfold OutgoingTripleRatchetOwn
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  exact pure_sepConj_intro_left ⟨hbnd, hpad⟩ (by dsimp only [otrSelfFields]; sep_perm)

private abbrev otrSharedTail (e : OtrEntry onExit pl ctx m F K B ops)
    (pad7 : List (BitVec 8)) (pa1 sa1 : Nat) : SepProp :=
  ptsToUninit e.sretPtr 120 ∗
  RustVecU8Own m.Block e.selfPtr .full e.otr.pqrState ∗
  otrSelfFields e.selfPtr e.otr e.otr.senderChainKey ∗
  ptsTo (e.selfPtr + 0xc1#64) .full pad7 ∗ ptsTo e.ptPtr e.dqPt e.ptext ∗
  e.addrOwn ∗ e.coinsAfter ∗ AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗
  m.Heap pa1 sa1

/-! ## 2. Shared CPS Pipeline Stages (`0x000..0x350`, Epilogue, Error) -/

/-- Stage A1 (`0x054..0x0c4`): `message_keys`, `generate_keys`, AES-256-CBC. -/
private theorem otr_encrypt_054_to_0c4
    (e : OtrEntry onExit pl ctx m F K B ops) (ok : OtrSendOk)
    (rb : MachineRegs) (pa1 sa1 : Nat)
    (hsp_cap : e.cap ≤ e.rb0.sp.toNat) (hregs : otrRegs054 e ok.stCap rb)
    (hpa1 : mallocPhysCost 32 + mallocPhysCost (otrOutLen e.ptext) ≤ pa1)
    (hsa1 : mallocSlotsCost 32 + mallocSlotsCost (otrOutLen e.ptext) ≤ sa1)
    (hk : ∀ (rbM : MachineRegs) (b : OtrBufs ok.s.msg.length) (pa3 sa3 : Nat),
      otrRegs0c4 e b.msgPtr ok.s.msg.length rbM →
      SimdCalleeSavedPreserved rb rbM →
      b.outPtr.toNat + (otrCtext ops e.otr ok.pqrKey e.ptext).length ≤ 2 ^ 64 →
      pa1 - mallocPhysCost 32 ≤ pa3 → sa1 - mallocSlotsCost 32 ≤ sa3 →
      Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x0c4#64)
        (ctx ∗ regsOwn rbM ∗ StackBelow e.sp e.rem ∗ otrFrame0c4 e ok b ∗
          VecU8TailOwn m.Block b.msgPtr b.msgCap ok.s.msg.length ∗
          ChainKeyAt (e.selfPtr + 0x98#64) .full e.otr.senderChainKey ∗
          ptsTo e.ptPtr e.dqPt e.ptext ∗
          ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗
          m.Heap (pa3 - mallocPhysCost (otrOutLen e.ptext))
            (sa3 - mallocSlotsCost (otrOutLen e.ptext)) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x054#64)
      (ctx ∗ regsOwn rb ∗ StackBelow e.sp e.rem ∗ otrFrame054 e ok ∗
        ChainKeyAt (e.selfPtr + 0x98#64) .full e.otr.senderChainKey ∗
        ptsTo e.ptPtr e.dqPt e.ptext ∗ AesHwStorageInv pl ∗ m.Heap pa1 sa1 ∗
        Frame) post := by
  obtain ⟨_, _, hsp1_al, hsp544, hsp_al, hrem⟩ := otr_sp_facts e hsp_cap
  have hrem_ckmk := hrem.1; have hrem_mkg := hrem.2.1
  have hrem_aes := hrem.2.2.1; have hself_bnd := e.hself_bnd
  have hpt_bnd := e.hpt_bnd; have hpt_len := e.hpt_len
  dsimp only [otrFrame054, otrRegs054, OtrEntry.sp] at *
  let mks := otrMks ops e.otr ok.pqrKey; let outLen := otrOutLen e.ptext
  let ctext := otrCtext ops e.otr ok.pqrKey e.ptext
  obtain ⟨houtPos, houtLt63, houtMaxReq, _⟩ := otrEncrypt_outLen_bounds hpt_len
  conv in regsOwn rb => rw [hregs]
  have hcode := ctx_otr_encrypt_code e.hctx
  have hven80 := e.hpl.no_veneers otrEncryptCoinsAtom.id 0x80
  have hven94 := e.hpl.no_veneers otrEncryptCoinsAtom.id 0x94
  have hvenb4 := e.hpl.no_veneers otrEncryptCoinsAtom.id 0xb4
  sym_open_inv [RustVecU8Own] as ⟨msgCap, msgPtr⟩
  have hmsgLe : ok.s.msg.length ≤ msgCap := ‹_›
  have hmsgLt63 : msgCap < 2 ^ 63 := ‹_›; have hmsgNe : msgPtr ≠ 0#64 := ‹_›
  have hmsgAddrBnd : msgPtr.toNat + msgCap ≤ 2 ^ 64 := ‹_›
  refine reaches_pull_ent (by sep_frame; exact Entails.rfl)
    (optVecU8Own_to_u64_q0 m.Block ((e.sp1 - 544#64) + 0x118#64) ok.s.key) ?_
  iterate 2 (rw [sepExists_sepConj_left]; refine Reaches.exists_left fun _ => ?_)
  rename_i keyW0 keyBs16; iterate 3 rw [sepConj_assoc]
  refine Reaches.pure_left fun hkeyBs16 => ?_
  have hf0_m := merge_u64_pair ((e.sp1 - 544#64) + 0xf0#64) ok.stPtr
    (BitVec.ofNat 64 ok.s.state.length)
  have h100_m := merge_u64_pair ((e.sp1 - 544#64) + 0x100#64) (BitVec.ofNat 64 msgCap) msgPtr
  have h110_m := merge_u64_pair ((e.sp1 - 544#64) + 0x110#64)
    (BitVec.ofNat 64 ok.s.msg.length) keyW0
  refine Reaches.mono_pre (by
    simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hf0_m h110_m ⊢
    sep_rw [hf0_m, h100_m, h110_m, vecU8_backing_split_read m.Block msgPtr msgCap
      ok.s.msg hmsgLe]; exact Entails.rfl) ?_
  sym_steps to 0x080
  have hkey_pack : (ptsToU64 ((e.sp1 - 544#64) + 0x1f0#64) .full keyW0 ∗
      ptsTo (((e.sp1 - 544#64) + 0x1f0#64) + 8#64) .full keyBs16 ∗
      OptVecU8Rest m.Block ok.s.key keyW0 keyBs16) ⊢
      OptVecU8Own m.Block ((e.sp1 - 544#64) + 0x1f0#64) .full
        (ok.pqrKey.map List.Vector.toList) := by
    rw [← ok.hskey]
    exact optVecU8Own_of_u64_q0 m.Block ((e.sp1 - 544#64) + 0x1f0#64) ok.s.key keyW0
      keyBs16 (by bv_omega)
  refine Reaches.mono_pre (by
    rw [leBytes128_exact hkeyBs16,
      show e.sp1 - 0x30#64 = (e.sp1 - 544#64) + 0x1f0#64 by bv_omega,
      show e.sp1 - 0x28#64 = ((e.sp1 - 544#64) + 0x1f0#64) + 8#64 by bv_omega]
    sep_rw [hkey_pack]; exact Entails.rfl) ?_
  forget_pts (e.sp1 - 544#64) + 0xe8#64, 8, (by simp)
  forget_merge (e.sp1 - 544#64) + 0xe8#64, 8, 16, (by simp)
  forget_merge (e.sp1 - 544#64) + 0xe8#64, 24, 16, (by simp)
  forget_merge (e.sp1 - 544#64) + 0xe8#64, 40, 16, (by simp)
  forget_merge (e.sp1 - 544#64) + 0xe8#64, 56, 16, hkeyBs16
  merge_uninit (e.sp1 - 544#64) + 0xe8#64, 72, 16
  have he8_al : ((e.sp1 - 544#64) + 0xe8#64).toNat % 8 = 0 := by bv_omega
  have he8_bnd : ((e.sp1 - 544#64) + 0xe8#64).toNat + 0x58 ≤ 2 ^ 64 := by bv_omega
  have h1f0_al : ((e.sp1 - 544#64) + 0x1f0#64).toNat % 8 = 0 := by bv_omega
  have h58_al : ((e.sp1 - 544#64) + 0x58#64).toNat % 8 = 0 := by bv_omega
  sym_call (e.hext.ck_message_keys_ok (e.selfPtr + 0x98#64) ((e.sp1 - 544#64) + 0xe8#64)
    .full e.otr.senderChainKey pa1 sa1)
  have hsimd1 := simdCalleeSavedPreserved_step (simdCalleeSavedPreserved_refl rb) hcs
  sym_open_inv as ⟨pa2, sa2⟩; sym_steps to 0x094
  refine Reaches.mono_pre (by
    rw [show e.sp1 - 0x30#64 = (e.sp1 - 544#64) + 0x1f0#64 by bv_omega]; exact Entails.rfl) ?_
  sym_call (e.hext.mkg_generate_keys_ok ((e.sp1 - 544#64) + 0xe8#64)
    ((e.sp1 - 544#64) + 0x1f0#64) ((e.sp1 - 544#64) + 0x58#64)
    (ops.ckMessageKeys e.otr.senderChainKey) ok.pqrKey pa2 sa2)
  have hsimd2 := simdCalleeSavedPreserved_step hsimd1 hcs
  sym_open_inv [MessageKeysAt] as ⟨pa3, sa3⟩; sym_steps to 0x0b4
  have hkey32 := keyToBytes32_len mks.cipherKey
  have hiv16 := blockToBytesLE_len mks.iv
  have hpa3_need : mallocPhysCost outLen ≤ pa3 := by dsimp only [outLen]; omega
  have hsa3_need : mallocSlotsCost outLen ≤ sa3 := by dsimp only [outLen]; omega
  refine Reaches.mono_pre (by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl) ?_
  sym_call (e.hext.aes256_cbc_encrypt_ok ((e.sp1 - 544#64) + 0xb0#64) e.ptPtr
    ((e.sp1 - 544#64) + 0x58#64) ((e.sp1 - 544#64) + 0x98#64) e.dqPt .full .full e.ptext
    (keyToBytes32 mks.cipherKey) (blockToBytesLE mks.iv) pa3 sa3)
  have hsimd3 := simdCalleeSavedPreserved_step hsimd2 hcs
  refine Reaches.mono_pre (by
    sep_rw [Entails.of_eq (aesCbcEncResultOwn_mk_eq m.Block
      ((e.sp1 - 544#64) + 0xb0#64) mks.cipherKey mks.iv e.ptext)]
    exact Entails.rfl) ?_
  dsimp only; sym_open_inv as ⟨outPtr⟩; have houtNe : outPtr ≠ 0#64 := ‹_›
  have hctNeNil : ctext ≠ [] := by
    intro hnil; have h0 := ctext_length_eq_outLen mks.cipherKey mks.iv e.ptext
    change ctext.length = outLen at h0; rw [hnil] at h0
    dsimp only [outLen, otrOutLen] at h0; simp at h0
  refine reaches_pull_ent (by sep_frame; exact Entails.rfl)
    (extract_pers (ptsTo_va_bound (addr := outPtr) (dq := .full) hctNeNil)) ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun hva => ?_
  have houtBnd : outPtr.toNat + ctext.length ≤ 2 ^ 64 :=
    Nat.le_trans hva (by decide : USER_VA_LIMIT ≤ 2 ^ 64)
  have hb8_m := merge_u64_pair ((e.sp1 - 544#64) + 0xb8#64) outPtr (BitVec.ofNat 64 outLen)
  refine Reaches.mono_pre (by
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb8_m ⊢
    sep_rw [hb8_m]; exact Entails.rfl) ?_
  sym_steps to 0x0c0; sym_branch hbr
  · rw [cmn1_ne_zero_of_lt_pow63 houtLt63] at hbr; cases hbr
  sym_bind_regs rbM
  let b : OtrBufs ok.s.msg.length :=
    ⟨outPtr, msgPtr, msgCap, houtNe, hmsgNe, hmsgLe, hmsgLt63, hmsgAddrBnd⟩
  refine Reaches.mono_pre (by dsimp only [otrFrame0c4, b]; sep_perm)
    (hk rbM b pa3 sa3 rfl (simdCalleeSavedPreserved_finish rbM hsimd3) houtBnd
      (by omega) (by omega))

/-- Stage A2 (`0x0c4..0x15c`): `SignalMessage::new`, staging, `sret` reclaim. -/
private theorem otr_encrypt_0c4_to_15c
    (e : OtrEntry onExit pl ctx m F K B ops) (ok : OtrSendOk)
    (b : OtrBufs ok.s.msg.length) (rbM : MachineRegs) (pa3 sa3 : Nat)
    (hsp_cap : e.cap ≤ e.rb0.sp.toNat)
    (hregs : otrRegs0c4 e b.msgPtr ok.s.msg.length rbM)
    (hout_bnd : b.outPtr.toNat + (otrCtext ops e.otr ok.pqrKey e.ptext).length ≤ 2 ^ 64)
    (hpa3 : mallocPhysCost (otrOutLen e.ptext) +
      maxOverSpqrMsgLen (B.signalMsgNewPhys (otrOutLen e.ptext)) ≤ pa3)
    (hsa3 : mallocSlotsCost (otrOutLen e.ptext) +
      maxOverSpqrMsgLen (B.signalMsgNewSlots (otrOutLen e.ptext)) ≤ sa3)
    (hsmDom : ops.smDom e.otr.sessionVersion (otrMks ops e.otr ok.pqrKey).macKey
      e.serializedAddrs e.otr.senderRatchetKey.publicKey e.otr.senderChainKey.index
      e.otr.previousCounter (otrCtext ops e.otr ok.pqrKey e.ptext)
      e.otr.localIdentityKey e.otr.remoteIdentityKey ok.s.msg)
    (hk : ∀ (rbPreCk : MachineRegs) (c : SmChunks) (pa4 sa4 : Nat),
      otrRegs15c e b.outPtr b.msgPtr c.cap rbPreCk →
      SimdCalleeSavedPreserved rbM rbPreCk →
      pa3 - (mallocPhysCost (otrOutLen e.ptext) +
        maxOverSpqrMsgLen (B.signalMsgNewPhys (otrOutLen e.ptext))) ≤ pa4 →
      sa3 - (mallocSlotsCost (otrOutLen e.ptext) +
        maxOverSpqrMsgLen (B.signalMsgNewSlots (otrOutLen e.ptext))) ≤ sa4 →
      Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x15c#64)
        (ctx ∗ regsOwn rbPreCk ∗ StackBelow e.sp e.rem ∗
          otrFrame15c e ok b c ∗
          otrSelfFields e.selfPtr e.otr e.otr.senderChainKey ∗
          e.addrOwn ∗ m.Heap pa4 sa4 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x0c4#64)
      (ctx ∗ regsOwn rbM ∗ StackBelow e.sp e.rem ∗ otrFrame0c4 e ok b ∗
        ptsToU64 (e.sp + 0x50#64) .full e.remoteAddrPtr ∗
        otrSelfFields e.selfPtr e.otr e.otr.senderChainKey ∗
        e.addrOwn ∗ m.Heap (pa3 - mallocPhysCost (otrOutLen e.ptext))
          (sa3 - mallocSlotsCost (otrOutLen e.ptext)) ∗ Frame) post := by
  obtain ⟨_, _, hsp1_al, hsp544, hsp_al, hrem⟩ := otr_sp_facts e hsp_cap
  have hrem_sm := hrem.2.2.2.1; have hself_bnd := e.hself_bnd
  have hmsg_le := b.hmsg_le; have hmsg_bnd := b.hmsg_bnd
  dsimp only [otrFrame0c4, otrSelfFields, otrRegs0c4, OtrEntry.sp] at *
  let mks := otrMks ops e.otr ok.pqrKey; let outLen := otrOutLen e.ptext
  let ctext := otrCtext ops e.otr ok.pqrKey e.ptext
  let smPair := otrSmPair ops e.otr ok.pqrKey e.ptext e.serializedAddrs ok.s
  obtain ⟨_, _, _, hsmMaxReqFn⟩ := otrEncrypt_outLen_bounds e.hpt_len
  have hctLenEq : ctext.length = outLen :=
    ctext_length_eq_outLen mks.cipherKey mks.iv e.ptext
  have hsmMaxReq : ctext.length + ok.s.msg.length + 256 ≤ MAX_MALLOC_REQ := by
    rw [hctLenEq]; exact hsmMaxReqFn ok.hmsg_len
  have hsmPhysLe := le_maxOverSpqrMsgLen (B.signalMsgNewPhys outLen) ok.hmsg_len
  have hsmSlotsLe := le_maxOverSpqrMsgLen (B.signalMsgNewSlots outLen) ok.hmsg_len
  have hsmPhysOk : B.signalMsgNewPhys ctext.length ok.s.msg.length ≤
      pa3 - mallocPhysCost outLen := by rw [hctLenEq]; dsimp only [outLen] at *; omega
  have hsmSlotsOk : B.signalMsgNewSlots ctext.length ok.s.msg.length ≤
      sa3 - mallocSlotsCost outLen := by rw [hctLenEq]; dsimp only [outLen] at *; omega
  have hmsgSliceBnd : b.msgPtr.toNat + ok.s.msg.length ≤ 2 ^ 64 := by omega
  conv in regsOwn rbM => rw [hregs]
  have hcode := ctx_otr_encrypt_code e.hctx
  have hven108 := e.hpl.no_veneers otrEncryptCoinsAtom.id 0x108
  sym_open_inv [KeyPairAt, PublicKeyAt, ChainKeyAt]
  have hb8_u32 := merge_u32_pair (e.selfPtr + 0xb8#64) e.otr.senderChainKey.index
    e.otr.previousCounter
  refine Reaches.mono_pre (by
    rw [show (e.selfPtr + 0x98#64) + 0x20#64 = e.selfPtr + 0xb8#64 by bv_omega]
    rw [show (e.selfPtr + 0xb8#64) + 4#64 = e.selfPtr + 0xbc#64 by bv_omega] at hb8_u32
    sep_rw [hb8_u32]; exact Entails.rfl) ?_
  sym_steps to 0x108
  have hsrk_pack : ptsTo ((e.sp1 - 544#64) + 0x160#64) .full
      e.otr.senderRatchetKey.publicKey.bytes.toList ⊢
      PublicKeyAt ((e.sp1 - 544#64) + 0x160#64) .full e.otr.senderRatchetKey.publicKey :=
    pure_sepConj_intro_left (by bv_omega) Entails.rfl
  have hkp_pack : (ptsTo (e.selfPtr + 0x18#64) .full
        e.otr.senderRatchetKey.publicKey.bytes.toList ∗
      PrivateKeyAt ((e.selfPtr + 0x18#64) + 32#64) .full e.otr.senderRatchetKey.privateKey) ⊢
      KeyPairAt (e.selfPtr + 0x18#64) .full e.otr.senderRatchetKey :=
    pure_sepConj_intro_left (by omega)
      (sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl))
  have hck_repack : (ptsTo (e.selfPtr + 0x98#64) .full
        (keyToBytes32 e.otr.senderChainKey.key) ∗
      ptsTo (e.selfPtr + 0xb8#64) .full
        (leBytes32 e.otr.senderChainKey.index ++ leBytes32 e.otr.previousCounter)) ⊢
      (ChainKeyAt (e.selfPtr + 0x98#64) .full e.otr.senderChainKey ∗
        ptsToU32 (e.selfPtr + 0xbc#64) .full e.otr.previousCounter) := by
    have hs := hb8_u32.symm
    rw [show (e.selfPtr + 0xb8#64) + 4#64 = e.selfPtr + 0xbc#64 by bv_omega] at hs
    rw [hs]; unfold ChainKeyAt
    rw [show (e.selfPtr + 0x98#64) + 0x20#64 = e.selfPtr + 0xb8#64 by bv_omega, ← sepConj_assoc]
    exact sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl)
  have hstackArgs := merge_3x16 (e.sp1 - 544#64)
    (leBytes64 b.outPtr ++ leBytes64 (BitVec.ofNat 64 outLen))
    (leBytes64 (e.selfPtr + 0x58#64) ++ leBytes64 (e.selfPtr + 0x78#64))
    (leBytes64 b.msgPtr ++ leBytes64 (BitVec.ofNat 64 ok.s.msg.length))
    (by simp) (by simp) (by simp)
  conv_rhs at hstackArgs => rw [← hctLenEq]
  simp only [← List.append_assoc] at hstackArgs
  have he8_al : ((e.sp1 - 544#64) + 0xe8#64).toNat % 8 = 0 := by bv_omega
  refine Reaches.mono_pre (by
    rw [leBytes128_readSlice_pair_32 (List.Vector.toList_length
          e.otr.senderRatchetKey.publicKey.bytes),
      show e.sp1 - 0xc0#64 = (e.sp1 - 544#64) + 0x160#64 by bv_omega,
      show (e.sp1 - 544#64) + BitVec.ofNat 64 (88 + 32) = (e.sp1 - 544#64) + 0x78#64 from rfl]
    sep_rw [hsrk_pack, hkp_pack, hck_repack, hstackArgs]; exact Entails.rfl) ?_
  sym_call (e.hext.signal_message_new_ok ((e.sp1 - 544#64) + 0x78#64)
    e.localAddrOptPtr e.remoteAddrPtr ((e.sp1 - 544#64) + 0x160#64) b.outPtr
    (e.selfPtr + 0x58#64) (e.selfPtr + 0x78#64) b.msgPtr ((e.sp1 - 544#64) + 0xe8#64)
    .full .full .full .full .full .full e.otr.sessionVersion mks.macKey e.addrOwn
    e.serializedAddrs e.otr.senderRatchetKey.publicKey e.otr.senderChainKey.index
    e.otr.previousCounter ctext ok.s.msg e.otr.localIdentityKey
    e.otr.remoteIdentityKey (pa3 - mallocPhysCost outLen)
    (sa3 - mallocSlotsCost outLen) e.haddr hsmDom)
  have hsimd1 := simdCalleeSavedPreserved_step (simdCalleeSavedPreserved_refl rbM) hcs
  sym_open_inv as ⟨pa4, sa4⟩
  have hpa4_le : pa3 - (mallocPhysCost outLen +
      maxOverSpqrMsgLen (B.signalMsgNewPhys outLen)) ≤ pa4 := by
    rw [hctLenEq] at *; dsimp only [outLen, otrOutLen] at *; omega
  have hsa4_le : sa3 - (mallocSlotsCost outLen +
      maxOverSpqrMsgLen (B.signalMsgNewSlots outLen)) ≤ sa4 := by
    rw [hctLenEq] at *; dsimp only [outLen, otrOutLen] at *; omega
  dsimp only [SignalMessageResultOwn]
  refine reaches_pull_ent (by sep_frame; exact Entails.rfl)
    (signalMessageOwn_to_chunks m.Block ((e.sp1 - 544#64) + 0xe8#64) smPair.1 smPair.2) ?_
  iterate 8 (rw [sepExists_sepConj_left]; refine Reaches.exists_left fun _ => ?_)
  rename_i smCap c0 c1 c2 c3 c4 c5 c6; iterate 9 rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hsmCapLt, h0, h1, h2, h3, h4, h5, h6⟩ => ?_
  let c : SmChunks := ⟨smCap, c0, c1, c2, c3, c4, c5, c6, h0, h1, h2, h3, h4, h5, h6⟩
  forget_pts (e.sp1 - 544#64) + 0xb0#64, 8, (by simp)
  forget_merge (e.sp1 - 544#64) + 0xb0#64, 8, 16, (by simp)
  merge_uninit (e.sp1 - 544#64) + 0xb0#64, 24, 32
  sym_steps to 0x128; sym_branch hbr
  · rw [cmn1_ne_zero_of_lt_pow63 hsmCapLt] at hbr; cases hbr
  sym_steps to 0x15c; sym_bind_regs rbPreCk
  forget_pts (e.sp1 - 544#64) + 0xe8#64, 8, (by simp)
  forget_merge (e.sp1 - 544#64) + 0xe8#64, 8, 16, c.h0
  forget_merge (e.sp1 - 544#64) + 0xe8#64, 24, 16, c.h1
  forget_merge (e.sp1 - 544#64) + 0xe8#64, 40, 16, c.h2
  forget_merge (e.sp1 - 544#64) + 0xe8#64, 56, 16, c.h3
  forget_merge (e.sp1 - 544#64) + 0xe8#64, 72, 16, c.h4
  forget_merge (e.sp1 - 544#64) + 0xe8#64, 88, 16, c.h5
  forget_merge (e.sp1 - 544#64) + 0xe8#64, 104, 16, c.h6
  refine Reaches.mono_pre (by
    dsimp only [otrFrame15c, otrSelfFields, otrSmStageSlots, otrSmBackings, OtrEntry.sp, c]
    rw [leBytes128_exact h0, leBytes128_exact h1, leBytes128_exact h2,
      leBytes128_exact h3, leBytes128_exact h4, leBytes128_exact h5,
      leBytes128_exact h6, show (104 + 16 : Nat) = 120 from rfl]
    sep_perm)
    (hk rbPreCk c pa4 sa4 rfl
      (simdCalleeSavedPreserved_finish rbPreCk hsimd1) hpa4_le hsa4_le)

/-- Stage B2 (`0x188..0x350`): state write-back, temp frees, frame pop. -/
private theorem otr_encrypt_188_to_350
    (e : OtrEntry onExit pl ctx m F K B ops) (ok : OtrSendOk)
    (b : OtrBufs ok.s.msg.length) (c : SmChunks)
    (hmctx : ctx ⊢ m.Ctx) (hrctx : ctx ⊢ RuntimeLoadedCtx pl)
    (rbJ : MachineRegs) (oldPtr : BitVec 64) (pad7_otr : List (BitVec 8))
    (oldCap pa4 sa4 : Nat) (hsp_cap : e.cap ≤ e.rb0.sp.toNat)
    (hregs : otrRegs188 e b.outPtr b.msgPtr c.cap rbJ)
    (hsret_bnd : e.sretPtr.toNat + 120 ≤ 2 ^ 64) (hpad7 : pad7_otr.length = 7)
    (hk : ∀ rb2 : MachineRegs,
      let smPair := otrSmPair ops e.otr ok.pqrKey e.ptext e.serializedAddrs ok.s
      let otr' := { e.otr with
        senderChainKey := ops.ckNextChainKey e.otr.senderChainKey
        pqrState := ok.s.state }
      rb2.sp = e.sp1 → SimdCalleeSavedPreserved rbJ rb2 →
      Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x350#64)
        (ctx ∗ regsOwn rb2 ∗ StackBelow e.sp1 (e.rem + 544) ∗
          SignalMessageResultOwn m.Block e.sretPtr .full (.ok smPair) ∗
          OutgoingTripleRatchetOwn m.Block e.selfPtr .full otr' ∗
          m.Heap pa4 sa4 ∗ Frame) post) :
    let outLen := otrOutLen e.ptext
    let ctext := otrCtext ops e.otr ok.pqrKey e.ptext
    let smPair := otrSmPair ops e.otr ok.pqrKey e.ptext e.serializedAddrs ok.s
    let nextCk := ops.ckNextChainKey e.otr.senderChainKey
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x188#64)
      (ctx ∗ regsOwn rbJ ∗ StackBelow e.sp e.rem ∗
        ptsToUninit e.sp 0x30 ∗
        ptsToU64 (e.sp + 0x30#64) .full (BitVec.ofNat 64 ok.s.state.length) ∗
        ptsTo (e.sp + 0x38#64) .full
          (leBytes64 ok.stPtr ++ leBytes64 (BitVec.ofNat 64 ok.stCap)) ∗
        ptsToU64 (e.sp + 0x48#64) .full (BitVec.ofNat 64 b.msgCap) ∗
        ptsToUninit (e.sp + 0x50#64) 0x98 ∗
        ptsTo (e.sp + 0xe8#64) .full (keyToBytes32 nextCk.key) ∗
        ptsToU32 (e.sp + 0x108#64) .full nextCk.index ∗
        ptsToUninit (e.sp + 0x10c#64) 0x74 ∗ otrSmStageSlots e.sp c ∗
        ptsToUninit e.sretPtr 120 ∗
        ptsToU64 e.selfPtr .full (BitVec.ofNat 64 oldCap) ∗
        ptsToU64 (e.selfPtr + 8#64) .full oldPtr ∗
        ptsToU64 (e.selfPtr + 0x10#64) .full (BitVec.ofNat 64 e.otr.pqrState.length) ∗
        otrVecBack m.Block ok.stPtr ok.stCap ok.s.state ∗
        otrSelfFields e.selfPtr e.otr nextCk ∗
        ptsTo (e.selfPtr + 0xc1#64) .full pad7_otr ∗
        otrSmBackings m.Block smPair c ∗
        ptsTo b.outPtr .full ctext ∗ m.Block b.outPtr outLen ∗
        ptsTo b.msgPtr .full ok.s.msg ∗
        VecU8TailOwn m.Block b.msgPtr b.msgCap ok.s.msg.length ∗
        m.Heap pa4 sa4 ∗ Frame) post := by
  obtain ⟨_, _, hsp1_al, hsp544, hsp_al, hrem⟩ := otr_sp_facts e hsp_cap
  have hrem_free := hrem.2.2.2.2.2.1; have hself_bnd := e.hself_bnd
  have hout_ne := b.hout_ne; have hmsg_ne := b.hmsg_ne
  have hmsg_lt63 := b.hmsg_lt63
  dsimp only [otrSelfFields, otrSmStageSlots, otrSmBackings, otrRegs188, OtrEntry.sp] at *
  let mks := otrMks ops e.otr ok.pqrKey; let outLen := otrOutLen e.ptext
  let ctext := otrCtext ops e.otr ok.pqrKey e.ptext
  let smPair := otrSmPair ops e.otr ok.pqrKey e.ptext e.serializedAddrs ok.s
  let nextCk := ops.ckNextChainKey e.otr.senderChainKey
  let otr' := { e.otr with senderChainKey := nextCk, pqrState := ok.s.state }
  obtain ⟨houtPos, houtLt63, _, _⟩ := otrEncrypt_outLen_bounds e.hpt_len
  have hct_len : ctext.length = outLen :=
    ctext_length_eq_outLen mks.cipherKey mks.iv e.ptext
  conv in regsOwn rbJ => rw [hregs]
  have hcode := ctx_otr_encrypt_code e.hctx
  have hven1d8 := e.hpl.no_veneers otrEncryptCoinsAtom.id 0x1d8
  have hven348 := e.hpl.no_veneers otrEncryptCoinsAtom.id 0x348
  refine Reaches.mono_pre (by
    sep_rw [merge_u64_pair e.selfPtr (BitVec.ofNat 64 oldCap) oldPtr]
    exact Entails.rfl) ?_
  sym_steps to 0x1c8
  have hself_split := (merge_u64_pair e.selfPtr (BitVec.ofNat 64 ok.stCap) ok.stPtr).symm
  have hstVec := pack_rustVecU8 m.Block e.selfPtr ok.stPtr ok.stCap ok.s.state
    (by omega) ok.hst_le ok.hst_lt63 ok.hst_ne ok.hst_bnd
  have hotrPack := otr_repack_self m.Block e.selfPtr otr' pad7_otr hself_bnd hpad7
  have hsmPack := signalMessageOwn_of_chunks m.Block e.sretPtr smPair.1 smPair.2
    c.cap c.c0 c.c1 c.c2 c.c3 c.c4 c.c5 c.c6 hsret_bnd c.h3 c.h4
  refine Reaches.mono_pre (by
    rw [readSlice_32 c.h0 c.h1, readSlice_16 c.h2, readSlice_32 c.h3 c.h4,
      readSlice_32 c.h5 c.h6, leBytes128_app_l c.h0, leBytes128_app_r c.h0 c.h1,
      leBytes128_exact c.h2, leBytes128_app_l c.h3, leBytes128_app_r c.h3 c.h4,
      leBytes128_app_l c.h5, leBytes128_app_r c.h5 c.h6]
    dsimp only [otrSelfFields] at hotrPack
    sep_rw [hself_split, hstVec, hotrPack, hsmPack]; exact Entails.rfl) ?_
  forget_pts (e.sp1 - 544#64) + 0xe8#64, 32, (keyToBytes32_len nextCk.key)
  forget_pts (e.sp1 - 544#64) + 0x180#64, 32, (by simp [c.h3, c.h4])
  forget_pts (e.sp1 - 544#64) + 0x1a0#64, 32, (by simp [c.h5, c.h6])
  forget_pts (e.sp1 - 544#64) + 0x1c0#64, 32, (by simp [c.h0, c.h1])
  forget_pts (e.sp1 - 544#64) + 0x1e0#64, 16, c.h2
  sym_branch hbr
  · exfalso
    have h0 := (ofNat64_eq_zero_iff (by dsimp only [outLen, otrOutLen]; omega)).mp hbr
    dsimp only [outLen, otrOutLen] at h0; omega
  sym_steps to 0x1d8
  forget_pts b.outPtr, outLen, hct_len
  sym_call (dealloc_block_no_refund_ok m e.hext.runtime hrctx hmctx b.outPtr
    outLen pa4 sa4)
  have hsimd1 := simdCalleeSavedPreserved_step (simdCalleeSavedPreserved_refl rbJ) hcs
  sym_steps to 0x1e0; sym_branch hbrMsg
  · sym_steps to 0x350; sym_stack_free; sym_bind_regs rb2
    exact Reaches.mono_pre (by dsimp only [SignalMessageResultOwn]; sep_perm)
      (hk rb2 rfl (simdCalleeSavedPreserved_finish rb2 hsimd1))
  · have hmsgCapNe : b.msgCap ≠ 0 := by intro h0; rw [h0] at hbrMsg; cases hbrMsg
    sym_steps to 0x348
    refine Reaches.mono_pre (by
      simp only [VecU8TailOwn, hmsgCapNe, ↓reduceIte]; exact Entails.rfl) ?_
    refine reaches_forget_vec_data b.msgPtr b.msgCap ok.s.msg b.hmsg_le
      (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_call (dealloc_block_no_refund_ok m e.hext.runtime hrctx hmctx b.msgPtr
      b.msgCap pa4 sa4)
    have hsimd2 := simdCalleeSavedPreserved_step hsimd1 hcs
    sym_steps to 0x350; sym_stack_free; sym_bind_regs rb2
    exact Reaches.mono_pre (by dsimp only [SignalMessageResultOwn]; sep_perm)
      (hk rb2 rfl (simdCalleeSavedPreserved_finish rb2 hsimd2))

/-- Stage B1 (`0x15c..0x188` -> `0x350`): `ChainKey::next_chain_key`,
old `pqrState` free, then `otr_encrypt_188_to_350`. -/
private theorem otr_encrypt_15c_to_350
    (e : OtrEntry onExit pl ctx m F K B ops) (ok : OtrSendOk)
    (b : OtrBufs ok.s.msg.length) (c : SmChunks)
    (hmctx : ctx ⊢ m.Ctx) (hrctx : ctx ⊢ RuntimeLoadedCtx pl)
    (rbPreCk : MachineRegs) (pad7_otr : List (BitVec 8)) (pa4 sa4 : Nat)
    (hsp_cap : e.cap ≤ e.rb0.sp.toNat)
    (hregs : otrRegs15c e b.outPtr b.msgPtr c.cap rbPreCk)
    (hsret_bnd : e.sretPtr.toNat + 120 ≤ 2 ^ 64) (hpad7 : pad7_otr.length = 7)
    (hidx : e.otr.senderChainKey.index ≠ BitVec.allOnes 32)
    (hk : ∀ rb2 : MachineRegs,
      let smPair := otrSmPair ops e.otr ok.pqrKey e.ptext e.serializedAddrs ok.s
      let otr' := { e.otr with
        senderChainKey := ops.ckNextChainKey e.otr.senderChainKey
        pqrState := ok.s.state }
      rb2.sp = e.sp1 → SimdCalleeSavedPreserved rbPreCk rb2 →
      Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x350#64)
        (ctx ∗ regsOwn rb2 ∗ StackBelow e.sp1 (e.rem + 544) ∗
          SignalMessageResultOwn m.Block e.sretPtr .full (.ok smPair) ∗
          OutgoingTripleRatchetOwn m.Block e.selfPtr .full otr' ∗
          m.Heap pa4 sa4 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x15c#64)
      (ctx ∗ regsOwn rbPreCk ∗ StackBelow e.sp e.rem ∗ otrFrame15c e ok b c ∗
        ptsToUninit e.sretPtr 120 ∗
        RustVecU8Own m.Block e.selfPtr .full e.otr.pqrState ∗
        otrVecBack m.Block ok.stPtr ok.stCap ok.s.state ∗
        VecU8TailOwn m.Block b.msgPtr b.msgCap ok.s.msg.length ∗
        otrSelfFields e.selfPtr e.otr e.otr.senderChainKey ∗
        ptsTo (e.selfPtr + 0xc1#64) .full pad7_otr ∗ m.Heap pa4 sa4 ∗ Frame) post := by
  obtain ⟨_, _, hsp1_al, hsp544, hsp_al, hrem⟩ := otr_sp_facts e hsp_cap
  have hrem_nextck := hrem.2.2.2.2.1; have hrem_free := hrem.2.2.2.2.2.1
  have hself_bnd := e.hself_bnd
  dsimp only [otrFrame15c, otrSelfFields, otrRegs15c, OtrEntry.sp] at *
  let mks := otrMks ops e.otr ok.pqrKey; let outLen := otrOutLen e.ptext
  let nextCk := ops.ckNextChainKey e.otr.senderChainKey
  conv in regsOwn rbPreCk => rw [hregs]
  have hcode := ctx_otr_encrypt_code e.hctx
  have hven15c := e.hpl.no_veneers otrEncryptCoinsAtom.id 0x15c
  have hven184 := e.hpl.no_veneers otrEncryptCoinsAtom.id 0x184
  sym_call (e.hext.ck_next_chain_key_ok (e.selfPtr + 0x98#64)
    ((e.sp1 - 544#64) + 0xe8#64) .full e.otr.senderChainKey pa4 sa4)
  have hsimd0 := simdCalleeSavedPreserved_step (simdCalleeSavedPreserved_refl rbPreCk) hcs
  forget_pts e.sp1 - 544#64, 0x30, (by simp)
  sym_open_inv [PublicKeyAt]
  forget_pts (e.sp1 - 544#64) + 0x160#64, 32,
    (List.Vector.toList_length e.otr.senderRatchetKey.publicKey.bytes)
  merge_uninit (e.sp1 - 544#64) + 0x10c#64, 84, 32
  forget_pts (e.sp1 - 544#64) + 0x50#64, 8, (by simp)
  forget_merge (e.sp1 - 544#64) + 0x50#64, 8, 32, (keyToBytes32_len mks.cipherKey)
  forget_merge (e.sp1 - 544#64) + 0x50#64, 40, 32, (keyToBytes32_len mks.macKey)
  forget_merge (e.sp1 - 544#64) + 0x50#64, 72, 16, (blockToBytesLE_len mks.iv)
  forget_merge (e.sp1 - 544#64) + 0x50#64, 88, 4, (by simp)
  merge_uninit (e.sp1 - 544#64) + 0x50#64, 92, 4
  forget_merge (e.sp1 - 544#64) + 0x50#64, 96, 32, (by simp)
  forget_merge (e.sp1 - 544#64) + 0x50#64, 128, 16, (by simp)
  merge_uninit (e.sp1 - 544#64) + 0x50#64, 144, 8
  have h30_split := (merge_u64_pair ((e.sp1 - 544#64) + 0x30#64)
    (BitVec.ofNat 64 ok.s.state.length) ok.stPtr).symm
  have h38_m := merge_u64_pair ((e.sp1 - 544#64) + 0x38#64) ok.stPtr
    (BitVec.ofNat 64 ok.stCap)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h30_split h38_m
  sym_open_inv [ChainKeyAt, RustVecU8Own] as ⟨oldCap, oldPtr⟩
  have holdLe : e.otr.pqrState.length ≤ oldCap := by omega
  have holdKey32 := keyToBytes32_len e.otr.senderChainKey.key
  have hnextKey32_ : (keyToBytes32 (ops.ckNextChainKey e.otr.senderChainKey).key).length = 32 :=
    keyToBytes32_len _
  have hnextKey32 := keyToBytes32_len nextCk.key
  have hck98_split := split_32_16 (e.selfPtr + 0x98#64)
    (keyToBytes32 e.otr.senderChainKey.key) holdKey32
  refine Reaches.mono_pre (by
    simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hck98_split ⊢
    sep_rw [h30_split, h38_m, hck98_split]; exact Entails.rfl) ?_
  sym_steps to 0x178
  have hnextCkPack : (ptsTo (e.selfPtr + 0x98#64) .full
        (leBytes128 (word128OfBytesLE (keyToBytes32 nextCk.key) 0)) ∗
      ptsTo (e.selfPtr + 0xa8#64) .full
        (leBytes128 (word128OfBytesLE (keyToBytes32 nextCk.key) 16)) ∗
      ptsToU32 (e.selfPtr + 0xb8#64) .full nextCk.index) ⊢
      ChainKeyAt (e.selfPtr + 0x98#64) .full nextCk := by
    have hm := ptsTo_append (addr := e.selfPtr + 0x98#64) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE (keyToBytes32 nextCk.key) 0))
      (bs2 := leBytes128 (word128OfBytesLE (keyToBytes32 nextCk.key) 16)) (by simp)
    rw [show (leBytes128 (word128OfBytesLE (keyToBytes32 nextCk.key) 0)).length = 16 by simp,
      show (e.selfPtr + 0x98#64) + 16#64 = e.selfPtr + 0xa8#64 by bv_omega,
      leBytes128_pair_32 hnextKey32] at hm
    sep_rw [hm.symm]; unfold ChainKeyAt
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
  refine Reaches.mono_pre (by
    dsimp only [nextCk] at hnextCkPack
    sep_rw [hnextCkPack]; exact Entails.rfl) ?_
  let finish188 := fun (rbJ : MachineRegs)
      (hregsJ : otrRegs188 e b.outPtr b.msgPtr c.cap rbJ)
      (hsimdJ : SimdCalleeSavedPreserved rbPreCk rbJ) =>
    otr_encrypt_188_to_350 e ok b c hmctx hrctx rbJ oldPtr pad7_otr oldCap pa4
      sa4 hsp_cap hregsJ hsret_bnd hpad7
      fun rb2 hsp2 hsimd2 => hk rb2 hsp2 (simdCalleeSavedPreserved_trans hsimdJ hsimd2)
  sym_branch hbrOld
  · sym_bind_regs rbJ
    exact Reaches.mono_pre (by dsimp only [otrSelfFields]; sep_perm)
      (finish188 rbJ rfl (simdCalleeSavedPreserved_finish rbJ hsimd0))
  · have holdCapNe : oldCap ≠ 0 := by intro h0; subst h0; cases hbrOld
    sym_steps to 0x184
    refine Reaches.mono_pre (by simp only [holdCapNe, ↓reduceIte]; exact Entails.rfl) ?_
    refine reaches_forget_vec_data oldPtr oldCap e.otr.pqrState holdLe (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    sym_call (dealloc_block_no_refund_ok m e.hext.runtime hrctx hmctx oldPtr
      oldCap pa4 sa4)
    have hsimd1 := simdCalleeSavedPreserved_step hsimd0 hcs; sym_bind_regs rbJ
    exact Reaches.mono_pre (by dsimp only [otrSelfFields]; sep_perm)
      (finish188 rbJ rfl (simdCalleeSavedPreserved_finish rbJ hsimd1))

private theorem otr_encrypt_epilogue_step {Q : SepProp}
    (e : OtrEntry onExit pl ctx m F K B ops) (rb2 : MachineRegs)
    (hsp_cap : e.cap ≤ e.rb0.sp.toNat) (hrb2_sp : rb2.sp = e.sp1)
    (hsimd : SimdCalleeSavedPreserved e.rb0 rb2) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x350#64)
      (ctx ∗ regsOwn rb2 ∗ StackBelow e.sp1 (e.rem + 544) ∗
        otrSavedRegs e.rb0 e.sp1 ∗ Q)
      (fun pc' => ⌜pc' = e.rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved e.rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow e.rb0.sp e.cap ∗ Q) := by
  obtain ⟨hsn640, hsp96, hsp1_al, _, _, _⟩ := otr_sp_facts e hsp_cap
  dsimp only [otrSavedRegs, OtrEntry.sp1] at *
  have hcs02 := calleeSavedPreserved_of_simd_only hsimd
  have hrb2_eq : rb2 = { rb2 with sp := e.rb0.sp - 96#64 } := by
    cases rb2; dsimp only at hrb2_sp ⊢; rw [hrb2_sp]
  rw [hrb2_eq, show e.rem + 544 = e.cap - 96 by dsimp only [OtrEntry.rem]; omega]
  have hcode := ctx_otr_encrypt_code e.hctx
  sym_steps to 0x368; sym_stack_free; sym_ret

private theorem otr_encrypt_err_step
    (e : OtrEntry onExit pl ctx m F K B ops)
    (rb : MachineRegs) (err : Error) (tail40 : List (BitVec 8))
    (pa1 sa1 : Nat) (hsp_cap : e.cap ≤ e.rb0.sp.toNat)
    (hrb_sp : rb.sp = e.sp) (hrb_x29 : rb.x29 = e.sp1)
    (hrb_x19 : rb.x19 = e.sretPtr) (hrb_x23 : rb.x23 = e.sp + 0xe8#64)
    (hsret_al : e.sretPtr.toNat % 8 = 0)
    (hsret_bnd : e.sretPtr.toNat + 120 ≤ 2 ^ 64) (htail40 : tail40.length = 40)
    (hpa1 : B.fmtInnerPhys ≤ pa1) (hsa1 : B.fmtInnerSlots ≤ sa1)
    (hfmt_bnd : match err with
      | .invalidParams msg => msg.toUTF8.data.toList.length ≤ 1048576
      | _ => True)
    (hk : ∀ (rb2 : MachineRegs) (pa2 sa2 : Nat),
      rb2.sp = e.sp1 → SimdCalleeSavedPreserved rb rb2 →
      pa1 - B.fmtInnerPhys ≤ pa2 → sa1 - B.fmtInnerSlots ≤ sa2 →
      Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x350#64)
        (ctx ∗ regsOwn rb2 ∗ StackBelow e.sp1 (e.rem + 544) ∗
          SignalMessageResultOwn m.Block e.sretPtr .full (.error .invalidState) ∗
          m.Heap pa2 sa2 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x1ec#64)
      (ctx ∗ regsOwn rb ∗ StackBelow e.sp e.rem ∗
        otrErrSlots e.sp e.remoteAddrPtr err tail40 ∗
        ptsToUninit e.sretPtr 120 ∗ m.Heap pa1 sa1 ∗ Frame) post := by
  obtain ⟨_, _, hsp1_al, hsp544, hsp_al, hrem⟩ := otr_sp_facts e hsp_cap
  have hrem_fmt := hrem.2.2.2.2.2.2
  dsimp only [otrErrSlots, OtrEntry.sp] at *
  have hrb_eq : rb = { rb with
      sp := e.sp1 - 544#64, x29 := e.sp1, x19 := e.sretPtr,
      x23 := (e.sp1 - 544#64) + 0xe8#64 } := by
    cases rb; dsimp only at *; subst_vars; rfl
  rw [hrb_eq]
  have hcode := ctx_otr_encrypt_code e.hctx
  have hven220 := e.hpl.no_veneers otrEncryptCoinsAtom.id 0x220
  refine reaches_pull_ent (by sep_frame; exact Entails.rfl)
    (spqrErrorOwn_to_chunks ((e.sp1 - 544#64) + 0xf0#64) err) ?_
  iterate 2 (rw [sepExists_sepConj_left]; refine Reaches.exists_left fun _ => ?_)
  rename_i c0 c1; iterate 3 rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hc0, hc1⟩ => ?_
  sym_steps to 0x220
  have herr_pack := spqrErrorOwn_of_chunks ((e.sp1 - 544#64) + 0xb0#64) err c0 c1
    (by bv_omega) hc0 hc1
  have h160_al : ((e.sp1 - 544#64) + 0x160#64).toNat % 8 = 0 := by bv_omega
  have h60_al : ((e.sp1 - 544#64) + 0x60#64).toNat % 8 = 0 := by bv_omega
  refine Reaches.mono_pre (by
    rw [leBytes128_exact hc0, leBytes64_word64_exact hc1,
      show e.sp1 - 0xc0#64 = (e.sp1 - 544#64) + 0x160#64 by bv_omega,
      show (e.sp1 - 544#64) + 0xc0#64 = ((e.sp1 - 544#64) + 0xb0#64) + 16#64 by bv_omega]
    sep_rw [herr_pack]; exact Entails.rfl) ?_
  sym_call (e.hext.fmt_inner_err_ok (pl.atomAddr str1_1_off567Atom.id)
    ((e.sp1 - 544#64) + 0x160#64) ((e.sp1 - 544#64) + 0xb0#64)
    ((e.sp1 - 544#64) + 0x60#64) .full err pa1 sa1 rfl
    (by cases err with | invalidParams _ => exact hfmt_bnd | _ => trivial))
  have hsimd1 := simdCalleeSavedPreserved_step (simdCalleeSavedPreserved_refl rb) hcs
  sym_open_inv [RustVecU8Own] as ⟨fmtBytes, pa2, sa2, fmtCap, fmtPtr⟩
  refine reaches_pull_ent (by sep_frame; exact Entails.rfl)
    (spqrErrorOwn_to_raw24 ((e.sp1 - 544#64) + 0xb0#64) err) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun errBs => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun herrBs => ?_
  refine Reaches.mono_pre (by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [merge_u64_pair ((e.sp1 - 544#64) + 0x60#64) (BitVec.ofNat 64 fmtCap) fmtPtr]
    exact Entails.rfl) ?_
  sym_steps to 0x350; sym_stack_free
  refine reaches_materialize_pull (e.sretPtr + 0x38#64) 64
    (by sep_frame; exact Entails.rfl) fun tail64 htail64 => ?_
  sym_bind_regs rb2
  let encPtr := pl.atomAddr lanon_0e93aae8a0e82aa84a1b3de7af9ca450_81Atom.id
  let tail16 := leBytes64 encPtr ++ leBytes64 7#64
  have hs0 := (merge_u64_pair e.sretPtr vecNoneNicheWord 0x8000000000000001#64).symm
  have hs10 := (merge_u64_pair (e.sretPtr + 0x10#64)
    (BitVec.ofNat 64 fmtCap) fmtPtr).symm
  have hs20 := (merge_u64_pair (e.sretPtr + 0x20#64)
    (BitVec.ofNat 64 fmtBytes.length) encPtr).symm
  have hs28 := merge_u64_pair (e.sretPtr + 0x28#64) encPtr 7#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs10 hs20 hs28
  have hfmtOwn := pack_rustVecU8 m.Block (e.sretPtr + 0x10#64) fmtPtr fmtCap
    fmtBytes (by bv_omega) ‹_› ‹_› ‹_› ‹_›
  have herrRes := signalMessageResultOwn_error_invalidState m.Block e.sretPtr
    fmtBytes tail16 tail64 hsret_bnd (by simp [tail16]) htail64
  refine Reaches.mono_pre (by
    dsimp only [vecNoneNicheWord] at hs0
    simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hfmtOwn ⊢
    rw [AtomSep.Pure.leBytes128_append fmtPtr (BitVec.ofNat 64 fmtCap),
      show BitVec.zeroExtend 64 (BitVec.truncate 32 7#64) = 7#64 from rfl]
    sep_rw [hs0, hs10, hs20, hs28, hfmtOwn, herrRes]; sep_perm)
    (hk rb2 pa2 sa2 rfl (simdCalleeSavedPreserved_finish rb2 hsimd1)
      (by omega) (by omega))

/-- Shared prologue (`0x000..0x050`, `spqr::send::<Coins>`) branching to either
`0x1ec` (error) or `0x054` (`Ok(s)`). -/
private theorem otr_encrypt_000_to_050
    (e : OtrEntry onExit pl ctx m F K B ops)
    (hnp : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) e.otr.pqrState
      (coinsTapePad e.tape) = false)
    (hsend_ok : ∀ sretS : BitVec 64,
      AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx
        (spqrSendCoinsSpec pl F K m.Heap m.Block sretS e.selfPtr e.nextPtr .full
          e.dqTape e.otr.pqrState e.tape e.physAvail e.slotsAvail e.sendPhysNeed
          e.sendSlotsNeed e.sendStackNeed))
    (hkErr : e.cap ≤ e.rb0.sp.toNat → ∀ (rbErr : MachineRegs)
        (err : Error) (pad7_otr tail40 : List (BitVec 8)) (pa1 sa1 : Nat),
      (send (spqrDeps F K) (spqrHkdfWith F) e.otr.pqrState
        (coinsTapePad e.tape)).1 = .error (.err err) →
      (spqrV1 F K).send e.otr.pqrState (coinsTapePad e.tape) = none →
      pad7_otr.length = 7 → tail40.length = 40 →
      B.fmtInnerPhys ≤ pa1 → B.fmtInnerSlots ≤ sa1 →
      e.physAvail - e.sendPhysNeed ≤ pa1 → e.slotsAvail - e.sendSlotsNeed ≤ sa1 →
      rbErr.sp = e.sp → rbErr.x29 = e.sp1 → rbErr.x19 = e.sretPtr →
      rbErr.x23 = e.sp + 0xe8#64 → SimdCalleeSavedPreserved e.rb0 rbErr →
      Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x1ec#64)
        (ctx ∗ regsOwn rbErr ∗ StackBelow e.sp e.rem ∗ otrSavedRegs e.rb0 e.sp1 ∗
          otrErrSlots e.sp e.remoteAddrPtr err tail40 ∗
          otrSharedTail e pad7_otr pa1 sa1 ∗ Frame) post)
    (hkOk : e.cap ≤ e.rb0.sp.toNat → ∀ (ok : OtrSendOk)
        (rbOk : MachineRegs) (pad7_otr : List (BitVec 8)) (pa1 sa1 : Nat),
      (spqrV1 F K).send e.otr.pqrState (coinsTapePad e.tape) =
        some (ok.s.state, ok.pqrKey, ok.s.msg) →
      pad7_otr.length = 7 →
      mallocPhysCost 32 + mallocPhysCost (otrOutLen e.ptext) +
        maxOverSpqrMsgLen (B.signalMsgNewPhys (otrOutLen e.ptext)) ≤ pa1 →
      mallocSlotsCost 32 + mallocSlotsCost (otrOutLen e.ptext) +
        maxOverSpqrMsgLen (B.signalMsgNewSlots (otrOutLen e.ptext)) ≤ sa1 →
      e.physAvail - e.sendPhysNeed ≤ pa1 → e.slotsAvail - e.sendSlotsNeed ≤ sa1 →
      otrRegs054 e ok.stCap rbOk → SimdCalleeSavedPreserved e.rb0 rbOk →
      Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id + 0x054#64)
        (ctx ∗ regsOwn rbOk ∗ StackBelow e.sp e.rem ∗ otrSavedRegs e.rb0 e.sp1 ∗
          otrFrame054 e ok ∗ ptsToU64 (e.sp + 0x50#64) .full e.remoteAddrPtr ∗
          otrVecBack m.Block ok.stPtr ok.stCap ok.s.state ∗
          otrSharedTail e pad7_otr pa1 sa1 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id)
      (ctx ∗ regsOwn e.rb0 ∗ StackBelow e.rb0.sp e.cap ∗ ptsToUninit e.sretPtr 120 ∗
        OutgoingTripleRatchetOwn m.Block e.selfPtr .full e.otr ∗
        ptsTo e.ptPtr e.dqPt e.ptext ∗ e.addrOwn ∗
        CoinsState pl e.dqTape e.nextPtr e.tape ∗
        (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗
        m.Heap e.physAvail e.slotsAvail ∗ Frame) post := by
  simp only [sepConj_assoc]
  have hnp_pure := sendPanicsPureB_of_sendPanicsB hnp
  have hcode := ctx_otr_encrypt_code e.hctx
  have hven44 := e.hpl.no_veneers otrEncryptCoinsAtom.id 0x44
  have hsp := e.hsp; have hself_al := e.hself_al; have hself_bnd := e.hself_bnd
  have hpqr_len := e.hpqr_len; have htight := e.htight; have hterm := e.hterm
  have hrb_eq : e.rb0 = { e.rb0 with
      x0 := e.sretPtr, x1 := e.selfPtr, x2 := e.ptPtr,
      x3 := BitVec.ofNat 64 e.ptext.length, x4 := e.localAddrOptPtr,
      x5 := e.remoteAddrPtr } := by
    cases h : e.rb0; have hx0 := e.hx0; have hx1 := e.hx1; have hx2 := e.hx2
    have hx3 := e.hx3; have hx4 := e.hx4; have hx5 := e.hx5
    rw [h] at hx0 hx1 hx2 hx3 hx4 hx5; dsimp only at hx0 hx1 hx2 hx3 hx4 hx5
    subst_vars; rfl
  conv in regsOwn e.rb0 => rw [hrb_eq]
  have hself24 : e.selfPtr.toNat + 24 ≤ 2 ^ 64 := by omega
  obtain ⟨hsn640, hsendStackOk, _⟩ := otr_stack_bounds_of_cap e.hcap
  obtain ⟨hsendPhysOk, _, _⟩ := otr_phys_bounds e.hpa (Nat.le_refl _)
  obtain ⟨hsendSlotsOk, _, _⟩ := otr_slots_bounds e.hsa (Nat.le_refl _)
  refine reaches_pull_ent (by sep_frame; exact Entails.rfl)
    (show StackBelow e.rb0.sp e.cap ⊢ ⌜e.cap ≤ e.rb0.sp.toNat⌝ ∗ StackBelow e.rb0.sp e.cap by
      unfold StackBelow; apply pure_sepConj_elim_left; intro h
      exact pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)) ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun hsp_cap => ?_
  obtain ⟨_, hsp96, hsp1_al, hsp544, hsp_al, _⟩ := otr_sp_facts e hsp_cap
  sym_open_inv [OutgoingTripleRatchetOwn] as ⟨pad7_otr⟩
  have hpad7 : pad7_otr.length = 7 := by omega
  sym_stack_alloc 96; sym_steps to 0x01c; sym_stack_alloc 544; sym_steps to 0x044
  have hsretS_al : (e.sp + 0xe8#64).toNat % 8 = 0 := by bv_omega
  have hsretS_bnd : (e.sp + 0xe8#64).toNat + 0x48 ≤ 2 ^ 64 := by bv_omega
  have hmlkem_ok : SpqrSendMlKemOk F True e.otr.pqrState := Or.inl trivial
  sym_call (hsend_ok (e.sp + 0xe8#64))
  have hsimd_send := simdCalleeSavedPreserved_step (simdCalleeSavedPreserved_refl e.rb0) hcs
  sym_open_inv as ⟨pa1, sa1⟩
  have hpa1_sub : e.physAvail - e.sendPhysNeed ≤ pa1 := by omega
  have hsa1_sub : e.slotsAvail - e.sendSlotsNeed ≤ sa1 := by omega
  obtain ⟨_, hpa1_fmt, hpa1_ok⟩ := otr_phys_bounds e.hpa hpa1_sub
  obtain ⟨_, hsa1_fmt, hsa1_ok⟩ := otr_slots_bounds e.hsa hsa1_sub
  rcases spqrSend_dichotomy hnp with
    ⟨err, hsend_err, hspqr_none⟩ |
    ⟨s, pqrKey, hsend_ok_eq, _, hskey, hspqr_some, hmsg_len⟩
  · refine Reaches.mono_pre (by
      rw [hsend_err]; dsimp only [SendResultOwn]; exact Entails.rfl) ?_
    sym_open_inv as ⟨tail40⟩; have htail40 : tail40.length = 40 := by omega
    refine Reaches.mono_pre (by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl) ?_
    sym_steps to 0x050; sym_branch hbr; sym_bind_regs rbErr
    exact Reaches.mono_pre (by
      dsimp only [otrSavedRegs, otrErrSlots, otrSharedTail, otrSelfFields]; sep_perm)
      (hkErr hsp_cap rbErr err pad7_otr tail40 pa1 sa1 hsend_err hspqr_none hpad7
        htail40 hpa1_fmt hsa1_fmt hpa1_sub hsa1_sub rfl rfl rfl rfl
        (simdCalleeSavedPreserved_finish rbErr hsimd_send))
  · refine Reaches.mono_pre (by
      rw [hsend_ok_eq]
      dsimp only [SendResultOwn, SpqrByteVecOwn, SpqrOptByteVecOwn]
      exact Entails.rfl) ?_
    refine reaches_pull_ent (by sep_frame; exact Entails.rfl)
      (by unfold RustVecU8Own; simp only [↓reduceIte]; exact Entails.rfl :
        RustVecU8Own m.Block (e.sp + 0xe8#64) .full s.state ⊢ _) ?_
    iterate 2 (rw [sepExists_sepConj_left]; refine Reaches.exists_left fun _ => ?_)
    rename_i stCap stPtr; rw [sepConj_assoc]
    refine Reaches.pure_left fun ⟨_, hst_le, hst_lt63, hst_ne, hst_bnd⟩ => ?_
    refine Reaches.mono_pre (by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl) ?_
    sym_steps to 0x050; sym_branch hbr
    · rw [cmn1_ne_zero_of_lt_pow63 hst_lt63] at hbr; cases hbr
    · sym_bind_regs rbOk
      let ok : OtrSendOk :=
        ⟨s, pqrKey, stCap, stPtr, hskey, hmsg_len, hst_le, hst_lt63, hst_ne, hst_bnd⟩
      exact Reaches.mono_pre (by
        dsimp only [ok, otrSavedRegs, otrFrame054, otrVecBack, otrSharedTail, otrSelfFields]
        sep_perm)
        (hkOk hsp_cap ok rbOk pad7_otr pa1 sa1 hspqr_some hpad7 hpa1_ok hsa1_ok
          hpa1_sub hsa1_sub rfl (simdCalleeSavedPreserved_finish rbOk hsimd_send))

end PrivateSteps

/-! ## 3. Headline `Reaches` & Panic Contracts -/

abbrev otrPostBody {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets} {ops : OtrMutOps F}
    (e : OtrEntry onExit pl ctx m F K B ops) : SepProp :=
  ∃ₛ physAfter slotsAfter : Nat, ∃ₛ aesSt : BitVec 8,
    ⌜e.physAvail - otrEncryptPhysNeed B e.sendPhysNeed e.ptext.length ≤ physAfter ∧
      e.slotsAvail - otrEncryptSlotsNeed B e.sendSlotsNeed e.ptext.length ≤ slotsAfter ∧
      (aesSt = 0xff#8 ∨ aesSt = 1#8)⌝ ∗
    (match otrEncryptPureOf ops K e.otr e.ptext e.serializedAddrs
        (coinsTapePad e.tape) with
     | .ok (smPair, otr') =>
       SignalMessageResultOwn m.Block e.sretPtr .full (.ok smPair) ∗
       OutgoingTripleRatchetOwn m.Block e.selfPtr .full otr'
     | .error err =>
       SignalMessageResultOwn m.Block e.sretPtr .full (.error err) ∗
       OutgoingTripleRatchetOwn m.Block e.selfPtr .full e.otr) ∗
    ptsTo e.ptPtr e.dqPt e.ptext ∗ e.addrOwn ∗
    CoinsState pl e.dqTape (spqrSendNextPtrAfter F K e.nextPtr e.otr.pqrState e.tape)
      (spqrSendTapeAfter F K e.otr.pqrState e.tape) ∗
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full aesSt ∗
    SpqrOnceStorageInv pl ∗ m.Heap physAfter slotsAfter

private theorem otr_post_intro {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets} {ops : OtrMutOps F}
    (e : OtrEntry onExit pl ctx m F K B ops) (pa sa : Nat) (aesSt : BitVec 8)
    (hpa : e.physAvail - otrEncryptPhysNeed B e.sendPhysNeed e.ptext.length ≤ pa)
    (hsa : e.slotsAvail - otrEncryptSlotsNeed B e.sendSlotsNeed e.ptext.length ≤ sa)
    (haes : aesSt = 0xff#8 ∨ aesSt = 1#8) {R : SepProp}
    (hR : R ⊢ match otrEncryptPureOf ops K e.otr e.ptext e.serializedAddrs
        (coinsTapePad e.tape) with
      | .ok (smPair, otr') =>
        SignalMessageResultOwn m.Block e.sretPtr .full (.ok smPair) ∗
        OutgoingTripleRatchetOwn m.Block e.selfPtr .full otr'
      | .error err =>
        SignalMessageResultOwn m.Block e.sretPtr .full (.error err) ∗
        OutgoingTripleRatchetOwn m.Block e.selfPtr .full e.otr) :
    (R ∗ ptsTo e.ptPtr e.dqPt e.ptext ∗ e.addrOwn ∗ e.coinsAfter ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) .full aesSt ∗
      SpqrOnceStorageInv pl ∗ m.Heap pa sa) ⊢ otrPostBody e := by
  dsimp only [otrPostBody]
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  refine Entails.trans ?_ (sepExists_intro _ aesSt)
  refine pure_sepConj_intro_left ⟨hpa, hsa, haes⟩ ?_
  sep_rw [hR]; sep_cancel

/-- Headline `Reaches` contract for `<OutgoingTripleRatchet>::encrypt::<Coins>`
(`otrEncryptCoinsAtom`), parameterized over `OtrEntry` and `spqrSendCoinsAtom`. -/
theorem otr_encrypt_mutant_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets} {ops : OtrMutOps F}
    (e : OtrEntry onExit pl ctx m F K B ops)
    (hmctx : ctx ⊢ m.Ctx) (hrctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hsret_al : e.sretPtr.toNat % 8 = 0) (hsret_bnd : e.sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hidx : e.otr.senderChainKey.index ≠ BitVec.allOnes 32)
    (hnp : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) e.otr.pqrState
      (coinsTapePad e.tape) = false)
    (hsmDom_of : OtrSmDomOf ops K e.otr e.ptext e.serializedAddrs e.tape)
    (hsend_ok : ∀ sretS : BitVec 64,
      AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx
        (spqrSendCoinsSpec pl F K m.Heap m.Block sretS e.selfPtr e.nextPtr .full
          e.dqTape e.otr.pqrState e.tape e.physAvail e.slotsAvail e.sendPhysNeed
          e.sendSlotsNeed e.sendStackNeed)) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id)
      (ctx ∗ regsOwn e.rb0 ∗ StackBelow e.rb0.sp e.cap ∗ ptsToUninit e.sretPtr 120 ∗
        OutgoingTripleRatchetOwn m.Block e.selfPtr .full e.otr ∗
        ptsTo e.ptPtr e.dqPt e.ptext ∗ e.addrOwn ∗
        CoinsState pl e.dqTape e.nextPtr e.tape ∗
        (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗
        m.Heap e.physAvail e.slotsAvail)
      (fun pc' => ⌜pc' = e.rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved e.rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow e.rb0.sp e.cap ∗ otrPostBody e) := by
  refine Reaches.mono_pre (by sep_perm)
    (otr_encrypt_000_to_050 (Frame := emp) e hnp hsend_ok ?_ ?_)
  · intro hsp_cap rbErr err pad7_otr tail40 pa1 sa1 hsend_err hspqr_none hpad7
      htail40 hpa1_fmt hsa1_fmt hpa1_sub hsa1_sub hrbE_sp hrbE_x29 hrbE_x19
      hrbE_x23 hsimdE
    refine Reaches.mono_pre (by dsimp only [otrSharedTail]; sep_frame; exact Entails.rfl)
      (otr_encrypt_err_step e rbErr err tail40 pa1 sa1 hsp_cap hrbE_sp hrbE_x29
        hrbE_x19 hrbE_x23 hsret_al hsret_bnd htail40 hpa1_fmt hsa1_fmt
        (by have h := spqrSend_fmt_bounded F K e.otr.pqrState (coinsTapePad e.tape) hsend_err
            cases err with | invalidParams _ => exact h | _ => trivial)
        fun rb2 pa2 sa2 hrb2_sp hsimd_err hpa2 hsa2 => ?_)
    sym_open_inv [AesHwStorageInv] as ⟨aesSt⟩
    have hotr_repack := otr_repack_self m.Block e.selfPtr e.otr pad7_otr e.hself_bnd hpad7
    have hQ := otr_post_intro
      (R := SignalMessageResultOwn m.Block e.sretPtr .full (.error .invalidState) ∗
        OutgoingTripleRatchetOwn m.Block e.selfPtr .full e.otr) e pa2 sa2 aesSt
      (by unfold otrEncryptPhysNeed; simp only [Nat.max_eq_max]; omega)
      (by unfold otrEncryptSlotsNeed; simp only [Nat.max_eq_max]; omega) ‹_›
      (by unfold otrEncryptPureOf; rw [hspqr_none]; exact Entails.rfl)
    refine Reaches.mono_pre ?_
      (otr_encrypt_epilogue_step e rb2 hsp_cap hrb2_sp
        (simdCalleeSavedPreserved_trans hsimdE hsimd_err))
    sep_rw [hotr_repack, hQ]; sep_cancel
  · intro hsp_cap ok rbOk pad7_otr pa1 sa1 hspqr_some hpad7 hpa1_ok hsa1_ok
      hpa1_sub hsa1_sub hregsOk hsimdOk
    refine Reaches.mono_pre (by dsimp only [otrSharedTail, otrSelfFields]; sep_frame; exact Entails.rfl)
      (otr_encrypt_054_to_0c4 e ok rbOk pa1 sa1 hsp_cap hregsOk (by omega) (by omega)
        fun rbM b pa3 sa3 hregsM hsimdM houtBnd hpa3 hsa3 => ?_)
    refine Reaches.mono_pre (by dsimp only [otrSelfFields]; sep_frame; exact Entails.rfl)
      (otr_encrypt_0c4_to_15c e ok b rbM pa3 sa3 hsp_cap hregsM houtBnd (by omega) (by omega)
        (hsmDom_of _ _ hspqr_some) fun rbPreCk c pa4 sa4 hregsP hsimdP hpa4 hsa4 => ?_)
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (otr_encrypt_15c_to_350 e ok b c hmctx hrctx rbPreCk pad7_otr pa4 sa4
        hsp_cap hregsP hsret_bnd hpad7 hidx fun rb2 hrb2_sp hsimd2 => ?_)
    have hQ := otr_post_intro
      (R := SignalMessageResultOwn m.Block e.sretPtr .full
          (.ok (otrSmPair ops e.otr ok.pqrKey e.ptext e.serializedAddrs ok.s)) ∗
        OutgoingTripleRatchetOwn m.Block e.selfPtr .full
          { e.otr with senderChainKey := ops.ckNextChainKey e.otr.senderChainKey
                       pqrState := ok.s.state }) e pa4 sa4 1#8
      (by dsimp only [otrOutLen] at hpa4; unfold otrEncryptPhysNeed; simp only [Nat.max_eq_max]; omega)
      (by dsimp only [otrOutLen] at hsa4; unfold otrEncryptSlotsNeed; simp only [Nat.max_eq_max]; omega)
      (Or.inr rfl) (by unfold otrEncryptPureOf; rw [hspqr_some]; exact Entails.rfl)
    refine Reaches.mono_pre ?_
      (otr_encrypt_epilogue_step e rb2 hsp_cap hrb2_sp
        (simdCalleeSavedPreserved_trans hsimdOk
          (simdCalleeSavedPreserved_trans hsimdM
            (simdCalleeSavedPreserved_trans hsimdP hsimd2))))
    sep_rw [hQ]; sep_cancel

/-- Combined panic contract for `<OutgoingTripleRatchet>::encrypt::<Coins>`
parameterized by `OtrEntry` (handles both `spqr::send` panic and
`senderChainKey.index = u32::MAX`). -/
theorem otr_encrypt_mutant_panic
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {B : CliSpqrSendBudgets} {ops : OtrMutOps F}
    {abortPre : SepProp}
    (e : OtrEntry onExit pl ctx m F K B ops)
    (hck_panic : ∀ (ckPtr sretPtr : BitVec 64) (dqCk : Dfrac) (ck : ChainKey)
        (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
        (chainKeyNextChainKeyPanicSpec m.Heap ckPtr sretPtr dqCk ck abortPre pa sa
          B.ckNextChainKeyStack))
    (hsmDom_of : OtrSmDomOf ops K e.otr e.ptext e.serializedAddrs e.tape)
    (hpan : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) e.otr.pqrState
        (coinsTapePad e.tape) = true ∨
      (((spqrV1 F K).send e.otr.pqrState (coinsTapePad e.tape)).isSome = true ∧
        e.otr.senderChainKey.index = BitVec.allOnes 32))
    (hsend_ok : ∀ sretS : BitVec 64,
      AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx
        (spqrSendCoinsSpec pl F K m.Heap m.Block sretS e.selfPtr e.nextPtr .full
          e.dqTape e.otr.pqrState e.tape e.physAvail e.slotsAvail e.sendPhysNeed
          e.sendSlotsNeed e.sendStackNeed))
    (hsend_panic : ∀ (rbS : MachineRegs) (sretS : BitVec 64),
      rbS.sp.toNat % 16 = 0 → rbS.x0 = sretS → rbS.x1 = e.selfPtr →
      sretS.toNat % 8 = 0 → sretS.toNat + 0x48 ≤ 2 ^ 64 →
      CryptoVerification.LibsignalSpqrV1.sendPanicsPureB (spqrDeps F K)
        (spqrHkdfWith F) e.otr.pqrState (coinsTapePad e.tape) = true →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id)
        (ctx ∗ regsOwn rbS ∗ StackBelow rbS.sp e.sendStackNeed ∗
          ptsToUninit sretS 0x48 ∗
          RustVecU8Own m.Block e.selfPtr .full e.otr.pqrState ∗
          CoinsState pl e.dqTape e.nextPtr e.tape ∗
          m.Heap e.physAvail e.slotsAvail ∗ SpqrOnceStorageInv pl ∗ abortPre)
        (fun _ => ⌜False⌝)) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id)
      (ctx ∗ regsOwn e.rb0 ∗ StackBelow e.rb0.sp e.cap ∗ ptsToUninit e.sretPtr 120 ∗
        OutgoingTripleRatchetOwn m.Block e.selfPtr .full e.otr ∗
        ptsTo e.ptPtr e.dqPt e.ptext ∗ e.addrOwn ∗
        CoinsState pl e.dqTape e.nextPtr e.tape ∗
        (AesHwStorageInv pl ∗ SpqrOnceStorageInv pl) ∗
        m.Heap e.physAvail e.slotsAvail ∗ abortPre) (fun _ => ⌜False⌝) := by
  have hcode := ctx_otr_encrypt_code e.hctx
  by_cases hpan_b :
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) e.otr.pqrState (coinsTapePad e.tape) = true
  · have hpan_pure : CryptoVerification.LibsignalSpqrV1.sendPanicsPureB
        (spqrDeps F K) (spqrHkdfWith F) e.otr.pqrState (coinsTapePad e.tape) = true := by
      rwa [← LibsignalBinary.Proofs.Cli.SpqrSendPanic.sendPanicsB_eq_sendPanicsPureB]
    have hsp := e.hsp
    have hcap640 : 640 + e.sendStackNeed ≤ e.cap := by
      obtain ⟨h1, h2, _⟩ := otr_stack_bounds_of_cap e.hcap; omega
    sym_open_inv [OutgoingTripleRatchetOwn]
    sym_stack_alloc 640; sym_steps to 0x044; sym_bind_regs rbCall
    let sp := e.rb0.sp - 640#64; let sretS := sp + 0xe8#64
    have hspCall : rbCall.sp = sp := by dsimp [rbCall, sp]; bv_omega
    refine step_atom_call26_enter (atom := otrEncryptCoinsAtom) (off := 0x44)
      (r := { offset := 0x44, kind := .call26,
              target := .atom spqrSendCoinsAtom.id 0, addend := 0 })
      hcode (by decide) rfl rfl rfl (e.hpl.no_veneers otrEncryptCoinsAtom.id 0x44)
      (by decide) (by decide) ?_
    dsimp only; rw [show pl.targetBase (.atom spqrSendCoinsAtom.id 0) =
      pl.atomAddr spqrSendCoinsAtom.id by simp [LinkPlacement.targetBase]]
    let rbS : MachineRegs :=
      { rbCall with x30 := (pl.atomAddr otrEncryptCoinsAtom.id + BitVec.ofNat 64 0x44) + 4#64 }
    have hcall := hsend_panic rbS sretS (by rw [hspCall]; dsimp [sp]; bv_omega)
      (by dsimp [rbS, rbCall, sretS, sp]; bv_omega)
      (by dsimp [rbS, rbCall]; exact e.hx1)
      (by dsimp [sretS, sp]; bv_omega) (by dsimp [sretS, sp]; bv_omega) hpan_pure
    have hsret_carve : ptsToUninit (e.rb0.sp - 640#64 + 88#64) 456 ⊢ ptsToUninit sretS 72 := by
      have h1 := ptsToUninit_add (addr := e.rb0.sp - 640#64 + 88#64) (m := 144) (n := 312) (by decide)
      have h2 := ptsToUninit_add (addr := sretS) (m := 72) (n := 240) (by decide)
      have ha : (e.rb0.sp - 640#64 + 88#64) + 144#64 = sretS := by dsimp [sretS, sp]; bv_omega
      rw [show (456 : Nat) = 144 + 312 from rfl, h1, ha,
        show (312 : Nat) = 72 + 240 from rfl, h2]; sep_cancel
    refine Reaches.mono_post (fun _ => pure_sepConj_elim_left False.elim)
      (Reaches.mono_pre ?_ (Reaches.frame emp hcall))
    dsimp only [rbS]; rw [hspCall]
    sep_rw [hsret_carve, stackBelow_shrink (sp := sp) (need := e.sendStackNeed)
      (cap := e.cap - 640) (by omega)]
    sep_cancel
  · have hnp : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) e.otr.pqrState
        (coinsTapePad e.tape) = false := Bool.eq_false_iff.mpr hpan_b
    obtain ⟨hsome, hidx_max⟩ := hpan.resolve_left hpan_b
    have hven15c := e.hpl.no_veneers otrEncryptCoinsAtom.id 0x15c
    refine otr_encrypt_000_to_050 (Frame := abortPre) e hnp hsend_ok
      (fun _ _ _ _ _ _ _ _ hnone => by rw [hnone] at hsome; cases hsome) ?_
    intro hsp_cap ok rbOk _ pa1 sa1 hspqr_some _ hpa1_ok hsa1_ok _ _ hregsOk _
    refine Reaches.mono_pre (by dsimp only [otrSharedTail, otrSelfFields]; sep_frame; exact Entails.rfl)
      (otr_encrypt_054_to_0c4 e ok rbOk pa1 sa1 hsp_cap hregsOk (by omega) (by omega)
        fun rbM b pa3 sa3 hregsM _ houtBnd _ _ => ?_)
    refine Reaches.mono_pre (by dsimp only [otrSelfFields]; sep_frame; exact Entails.rfl)
      (otr_encrypt_0c4_to_15c e ok b rbM pa3 sa3 hsp_cap hregsM houtBnd (by omega) (by omega)
        (hsmDom_of _ _ hspqr_some) fun rbPreCk _ pa4 sa4 hregsP _ _ _ => ?_)
    obtain ⟨_, _, hsp1_al, hsp544, hsp_al, hrem⟩ := otr_sp_facts e hsp_cap
    have hspP_e8_bnd : (e.sp + 0xe8#64).toNat + 36 ≤ 2 ^ 64 := by bv_omega
    have hrem_nextck := hrem.2.2.2.2.1
    dsimp only [otrRegs15c] at hregsP
    conv in regsOwn rbPreCk => rw [hregsP]
    refine Reaches.mono_pre
      ((by dsimp only [otrFrame15c, otrSelfFields]
           rw [show (120 : Nat) = 36 + 84 from rfl, ptsToUninit_add (by decide)]
           sep_cancel) :
        _ ⊢ ctx ∗ regsOwn _ ∗ StackBelow e.sp e.rem ∗
          ptsToUninit (e.sp + 0xe8#64) 36 ∗
          ChainKeyAt (e.selfPtr + 0x98#64) .full e.otr.senderChainKey ∗
          m.Heap pa4 sa4 ∗ abortPre) ?_
    sym_call (hck_panic (e.selfPtr + 0x98#64) (e.sp + 0xe8#64) .full
      e.otr.senderChainKey pa4 sa4)
    exact reaches_false_elim

end BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant
