/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
import ProofLib.VDec
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import BugInjection.Proofs.Computational.SynSkipKey.VDecTryDecryptKit
import BugInjection.Proofs.Computational.SynSkipKey.Bug08TryDecryptDecomp

/-!
# `Bug08` `try_decrypt_with_state<Coins>` No-Eviction DH-Ratchet Proof (`SynSkipKey.Bug08TryDecrypt`)

Verifies `Synthetic/Bug08`'s mutated `try_decrypt_with_state<Coins>` atom (where
`RatchetState::dh_ratchet_step` omits `MAX_RECEIVER_CHAINS` eviction) on the DH-ratchet
path (`find_receiver_chain_key = Ok(None)`) via the pruned 28-block `Bug08TryDecryptDecomp`
(`decide +kernel`).
-/

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug08TryDecrypt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiCallOk
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  emp_sepConj sepConj_emp sepConj_mono_left pure_sepConj_elim_left pure_sepConj_intro_left
  sepExists_intro sepExists_elim sepImp_mp ptsTo_nil
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey IdentityKey ChainKey SenderChain ReceiverChain
  RatchetState TripleRatchet SignalMessage MessageType MessageKeyGenerator aesCbcDecrypt
)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (MlKem Recv spqrDeps spqrHkdfWith recv recvKeyToSalt?)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (AesCbcDecResultOwn aes256CbcDecryptSpec)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  messageTypeByte ResultNeg2AnyErrOwn RustVecU8Own OptVecU8Own RustBoxSliceOwn OptBoxSliceOwn
  PublicKeyAt PrivateKeyAt IdentityKeyAt ChainKeyAt OptSenderChainAt
  OptProtoChainKeyOwn ProtoChainData ProtoChainSliceOwn VecProtoChainOwn
  RatchetStateOwn TripleRatchetOwn TripleRatchetResultOwn ProtoSessionData SessionStructureOwn
  ProtocolAddressOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Cli.Coins (
  CoinsPlacement CoinsCodeCtx CoinsState coinsFillUninitSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey serializeProtocolAddresses BoxSliceRegsOwn LocalIkResultOwn RemoteIkResultOwn
  FindRecvChainKeyResultOwn MessageKeysAt ConsumeMessageKeyResultOwn CreateChainResultOwn
  SpqrRecvResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool identityKeyIsSameAccountSpec signalMessageVerifyMacSpec
  privateKeyDerivePubBytesSpec publicKeySerializeSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateLocalIkSpec sessionStateRemoteIkSpec clearUnackPreKeyMsgSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  evalMkgGenerateKeys applyTrProto mkgGenerateKeysSpec
  ratchetConsumeMessageKeySpec ratchetFindRecvChainKeySpec chainKeyToPbSpec
  rootKeyCreateChainSpec rawVecGrowOneSpec x25519Drop32CallSpec
  trFromSessionStateSpec trApplyToSessionStateSpec spqrRecvSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (protocolAddressFmtSpec)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  ofNat64_eq_zero_iff ptsToU64_pair_eq reloc_vecU8 reloc_optChainKey
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (hs_x25519Pubkey_len)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (leBytes128_word128_exact)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (ProtocolAddrFmtOk)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (serviceIdParse_length_le_1048576)
open LibsignalBinary.Proofs.Cli.RatchetDefs (evalDhRatchetStep)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (
  evalIsSelfSend evalTryDecryptWithStateGen applyTrProto_trSessionAfter_eq
  tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed tryDecryptWithStateSpec
)
open BugInjection.Proofs.Computational.SynSkipKey.VDecTryDecryptKit
open BugInjection.Proofs.Computational.SynSkipKey.Bug08TryDecryptDecomp (
  bug08TryDecryptMachCFG bug08TryDecryptHints bug08TryDecryptIR
  bug08TryDecrypt_decompiled bug08TryDecrypt_all64
)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok CalleeEnv IRReaches allocasUninit)
open VDec.Lift (
  abiCallSpec abiCallPost calleeEnvOfList calleeEntriesOk_cons calleeEntriesOk_nil
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
)

public section

abbrev bug08TryDecryptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom

abbrev bug08FmtVtableAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_159AtomId

/-! ## 1. Pure No-Eviction DH-Ratchet Predicate & Callee Environment -/

/-- Pure no-eviction DH ratchet step modeling Bug08's omitted `MAX_RECEIVER_CHAINS` eviction loop. -/
@[expose] def bug08EvalDhRatchetStep (pops : CliProtocolModelOps) (rs : RatchetState)
    (theirEk : PublicKey) (tape : List (BitVec 8)) : Option (RatchetState × ChainKey) :=
  match rs.senderChain with
  | none => none
  | some oldSc =>
    match pops.createChainEval (keyToBytes32 rs.rootKey) theirEk oldSc.ratchetKey.privateKey with
    | .error _ => none
    | .ok (rk1, recvCk) =>
      if h32 : (tape.take 32).length = 32 then
        let newPriv : PrivateKey := ⟨clampScalar ⟨tape.take 32, h32⟩⟩
        let newPub : PublicKey := ⟨⟨x25519Pubkey newPriv.bytes.toList, hs_x25519Pubkey_len _⟩⟩
        match pops.createChainEval rk1 theirEk newPriv with
        | .error _ => none
        | .ok (rk2, sendCk) =>
          let prevCtr : BitVec 32 :=
            if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
          let newRc : ReceiverChain := ⟨theirEk, some recvCk, []⟩
          some ({ rs with
            rootKey := bytesToKey32 rk2
            senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
            receiverChains := rs.receiverChains ++ [newRc]
            previousCounter := prevCtr }, recvCk)
      else none

/-- Witness-scoped DH-ratchet hit precondition for Bug08's `try_decrypt_with_state<Coins>`:
`find_receiver_chain_key = Ok(None)`, `senderChain = some oldSc`, both `create_chain` calls
succeed, no receiver chain is evicted, and clean `consume_message_key`, `spqr::recv`,
`verify_mac_with_addresses`, and `aes_256_cbc_decrypt` succeed. -/
@[expose] def Bug08TryDecryptDhPre (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev : BitVec 8)
    (recipientName : List (BitVec 8)) (recipientDev : BitVec 8)
    (tape : List (BitVec 8)) : Prop :=
  ∃ (localIk remoteIk : IdentityKey) (tr : TripleRatchet (List (BitVec 8)))
    (oldSc : SenderChain) (rk1 rk2 : List (BitVec 8)) (recvCk sendCk : ChainKey)
    (rs1 rs2 : RatchetState) (mkg : MessageKeyGenerator)
    (spqrOut : Recv) (salt : CryptoGames.HKDF.Salt) (pt : List (BitVec 8)),
    decodeIdentityKey sd.localIdentityPublic = .ok localIk ∧
    sd.remoteIdentityPublic.isEmpty = false ∧
    decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk ∧
    pops.trExtract sd (isSameAccountBool localIk recipientName remoteIk senderName) = .ok tr ∧
    (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
    tr.ratchet.senderChain = some oldSc ∧
    pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey
      oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
    32 ≤ tape.length ∧
    (∀ (h32 : (tape.take 32).length = 32),
      pops.createChainEval rk1 sm.senderRatchetKey ⟨clampScalar ⟨tape.take 32, h32⟩⟩ = .ok (rk2, sendCk)) ∧
    evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs1, recvCk) ∧
    ChainsOk rs1 ∧
    pops.consumeMkEval F sm.senderRatchetKey recvCk sm.counter msgType rs1 = (.ok mkg, rs2) ∧
    mkg.seed.length < 2 ^ 61 ∧
    pops.spqrRecvTerminates tr.pqrState sm.pqRatchet ∧
    recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut ∧
    recvKeyToSalt? spqrOut.key = some salt ∧
    pops.verifyMacEval F sm
      (serializeProtocolAddresses uuidTryParse senderName (senderDev.zeroExtend 32)
        recipientName (recipientDev.zeroExtend 32))
      tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed mkg) salt).macKey = true ∧
    aesCbcDecrypt aes256Dec
      (bytesToKey (keyToBytes32 (evalMkgGenerateKeys F (.seed mkg) salt).cipherKey))
      (bytesToBlock (blockToBytesLE (evalMkgGenerateKeys F (.seed mkg) salt).iv))
      sm.ciphertext = some pt

end

private def b08Mcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Nat :=
  48 + tdMcsBase m pops

private def b08Callees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) : CalleeEnv :=
  calleeEnvOfList pl bug08TryDecryptMachCFG.symSigs
    (tdCommon20Preds!(pl, m, F, K, pops, abortPre,
      tdX25519DropPred!(pops), tdAddrFmtPred!(pl, m, pops), tdMemcpyPred!, tdCoinsFillPred!(pl)))

private theorem b08_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hcode_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hcode_coins : ctx ⊢ CoinsCodeCtx pl)
    (hrtPl : RuntimePlacement pl) (hcoinsPl : CoinsPlacement pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hno_ven_td : ∀ off, pl.veneerAt bug08TryDecryptAtom.id off = none)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops)
    (hmlkem : pops.allowMlKem := by trivial) :
    VDec.Lift.CalleeAbiEnv onExit bug08TryDecryptAtom pl ctx (b08Mcs m pops)
      bug08TryDecryptMachCFG.symSigs (b08Callees m F K pops abortPre)
      bug08TryDecryptMachCFG.sretSyms := by
  have hmcs : tdMcsBase m pops ≤ b08Mcs m pops := by dsimp [tdMcsBase, b08Mcs]; omega
  refine tdCommon20CalleeAbiEnv hno_ven_td hmcs hrtPl hrt hm pext hmlkem ?_
  refine calleeEntriesOk_cons (tdEntry_x25519Drop hno_ven_td hmcs pext) ?_
  refine calleeEntriesOk_cons (tdEntry_addrFmt hno_ven_td hmcs hfmt_ok) ?_
  refine calleeEntriesOk_cons (tdEntry_memcpy hno_ven_td hcode_mc hsym_mc) ?_
  exact calleeEntriesOk_cons (tdEntry_coinsFill hno_ven_td hmcs hcode_coins hcoinsPl)
    calleeEntriesOk_nil

private theorem ab0_off_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas
      bug08TryDecryptHints.layout.allocaOffs ab)
    {off len : Nat} (hle : off + len ≤ 1332) :
    (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 :=
  td_ab0_off_bound hab rfl hle

private theorem ab0_off_ne_zero {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas
      bug08TryDecryptHints.layout.allocaOffs ab)
    {off : Nat} (hle : off < 1332) : ab 0 + BitVec.ofNat 64 off ≠ 0#64 :=
  td_ab0_off_ne_zero hab rfl hle

private theorem ab0_align8 {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas
      bug08TryDecryptHints.layout.allocaOffs ab)
    {off : Nat} (h4 : off % 8 = 4) (hle : off ≤ 1332) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 :=
  td_ab0_align8 hab rfl rfl (by omega) hle

private theorem b08_allocas_eq (ab : AllocaId → BitVec 64) :
    allocasUninit ab bug08TryDecryptIR.allocas 0 = ptsToUninit (ab 0) 1332 := by
  simp [bug08TryDecryptIR, allocasUninit, sepConj_emp]

section StageHelpers

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
  (abortPre : SepProp) (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp)

/-! ## 2. Stage 1: Identity Keys & `is_same_account` (Blocks 0, 1, 3, 4 -> 5) -/

private theorem b08_blk0_to_5_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas
      bug08TryDecryptHints.layout.allocaOffs ab)
    (sretPtr statePtr senderPtr receiverPtr smPtr msgTypeV sessType : BitVec 64)
    (dqS dqR : Dfrac) (sd : ProtoSessionData) (localIk remoteIk : IdentityKey)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (hlik_len : sd.localIdentityPublic.length < 2 ^ 63)
    (hrik_len : sd.remoteIdentityPublic.length < 2 ^ 63)
    (hlik_ok : decodeIdentityKey sd.localIdentityPublic = .ok localIk)
    (hrem_ne : sd.remoteIdentityPublic.isEmpty = false)
    (hrik_ok : decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk)
    (hk5 : ∀ selfW : BitVec 64,
      (selfW.truncate 32 != 0#32) = isSameAccountBool localIk recipientName remoteIk senderName →
      IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 5
        [.i64 statePtr, .i64 selfW, .i64 smPtr,
         .i64 (BitVec.zeroExtend 64 (sessType.truncate 32)), .i64 receiverPtr,
         .i64 (BitVec.zeroExtend 64 (msgTypeV.truncate 32)), .i64 sretPtr]
        (ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          ptsToUninit (ab 0 + 28#64) 1304 ∗
          SessionStructureOwn m.Block statePtr .full sd ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ Keep)) :
    IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 0
      [.i64 sretPtr, .i64 statePtr, .i64 senderPtr, .i64 receiverPtr,
       .i64 smPtr, .i64 msgTypeV, .i64 sessType]
      (ptsToUninit (ab 0) 1332 ∗
        SessionStructureOwn m.Block statePtr .full sd ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ Keep) := by
  ir_enter
  ir_alloca_split (ab 0), [20, 8, 344, 56, 904]
  ir_steps
  ir_call (sessionStateLocalIkSpec m.Block (ab 0 + 372#64) statePtr .full sd pops.callStack)
  · rw [hlik_ok]; dsimp only [LocalIkResultOwn, IdentityKeyAt, PublicKeyAt]
    ir_exists pad23; ir_pure_left ⟨_, h23⟩; ir_pure_left _
    ir_steps; ir_branch_bv heq
    · exfalso; revert heq; decide
    · ir_enter
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      let lb := localIk.publicKey.bytes.toList
      have hlb32 : lb.length = 32 := localIk.publicKey.bytes.toList_length
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        split_ik32_4_3_8_8_8_1 (ab 0 + 373#64) lb hlb32]
      ir_alloca_split (ab 0 + 428#64), [312, 3, 1, 3, 8, 8, 8, 1, 320, 8, 1, 231]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_steps
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        reassoc_ik32_4_3 (ab 0 + 373#64) lb hlb32]
      ir_steps
      rw [show (ab 0 + BitVec.ofInt 64 676 + 67#64 : BitVec 64) = ab 0 + 743#64 by bv_omega,
          leBytes32_word32_exact (by simp [hlb32]),
          show (lb.take 4).take 3 = lb.take 3 by simp [List.take_take]]
      ir_alloca_reclaim (ab 0 + 372#64), 56, [1, 3, 4, 8, 8, 8, 1, 23]
      simp only [BitVec.add_assoc]
      ir_call (sessionStateRemoteIkSpec m.Block (ab 0 + 372#64) statePtr .full sd pops.callStack)
      · rw [show (if sd.remoteIdentityPublic.isEmpty then Except.ok none
              else (decodeIdentityKey sd.remoteIdentityPublic).map some) = .ok (some remoteIk) by
            simp [hrem_ne, hrik_ok, Except.map]]
        dsimp only [RemoteIkResultOwn, IdentityKeyAt, PublicKeyAt]
        ir_exists pad22; ir_pure_left ⟨_, h22⟩; ir_pure_left _
        ir_steps; ir_branch_bv hne
        · ir_enter
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          let rb := remoteIk.publicKey.bytes.toList
          have hrb32 : rb.length = 32 := remoteIk.publicKey.bytes.toList_length
          ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
            split_ik32_4_2_8_8_1_8_1 (ab 0 + 374#64) rb hrb32]
          ir_alloca_split (ab 0 + 428#64), [264, 4, 2, 42]
          ir_alloca_split (ab 0 + 772#64), [160, 8, 1, 151]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_steps; ir_branch_bv hbit
          · exfalso; revert hbit; decide
          · ir_enter
            ir_alloca_reclaim (ab 0 + 372#64), 56, [1, 1, 4, 2, 8, 8, 1, 8, 1, 22]
            ir_alloca_split (ab 0 + 372#64), [8, 1, 47]
            ir_alloca_split (ab 0 + 28#64), [4, 2, 1, 8, 8, 8, 1, 312]
            ir_steps
            ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
              (reassoc_ik32_8_1 (ab 0 + 372#64) ((rb.drop 6).take 8) ((rb.drop 14).take 8)
                (by simp [hrb32]) (by simp [hrb32]))]
            ir_steps
            simp only [BitVec.add_assoc, trunc8_zext32, trunc16_zext32]
            ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
              (pack_ik32_3_4_8_8_8_1 (ab 0 + 740#64) localIk
                (ab0_off_bound hab (off := 740) (len := 32) (by omega)))]
            ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
              (pack_ik32_4_2_1_8_8_8_1 (ab 0 + 28#64) remoteIk
                (ab0_off_bound hab (off := 28) (len := 32) (by omega)))]
            ir_call (identityKeyIsSameAccountSpec m.Block (ab 0 + 740#64) receiverPtr
                (ab 0 + 28#64) senderPtr .full dqR .full dqS
                localIk recipientName recipientDev32 remoteIk senderName senderDev32) with resW
            · ir_pure_left hresW
              ir_steps
              dsimp only [IdentityKeyAt, PublicKeyAt]; ir_pure_left _; ir_pure_left _
              have _hlik32 := localIk.publicKey.bytes.toList_length
              have _hrik32 := remoteIk.publicKey.bytes.toList_length
              ir_alloca_reclaim (ab 0 + 28#64), 344, [32, 312]
              ir_alloca_reclaim (ab 0 + 372#64), 56, [1, 8, 47]
              ir_alloca_reclaim (ab 0 + 428#64), 312, [264, 4, 2, 42]
              ir_alloca_reclaim (ab 0 + 740#64), 592, [32, 160, 8, 1, 151, 8, 1, 231]
              ir_alloca_reclaim (ab 0 + 28#64), 1304, [344, 56, 312, 592]
              exact IRReaches.conseq (by sep_perm)
                (hk5 (BitVec.zeroExtend 64 (resW.truncate 32))
                  (zext64_trunc32_bne0_of_eq resW _ hresW))
            · exact ⟨rfl, rfl, rfl, rfl⟩
        · exfalso; revert hne; decide
      · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 372) (len := 56) (by omega), hrik_len⟩
  · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 56) (by omega), hlik_len⟩

/-! ## 3. Stage 2: `from_session_state` + `find_receiver_chain_key = Ok(None)` + `create_chain` #1 -/

private theorem b08_blk5_to_30_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas
      bug08TryDecryptHints.layout.allocaOffs ab)
    (statePtr selfW smPtr sessType32 receiverPtr msgType32 sretPtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (sd : ProtoSessionData) (selfS : Bool)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1 : List (BitVec 8)) (recvCk : ChainKey)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (pa sa : Nat)
    (hself : (selfW.truncate 32 != 0#32) = selfS)
    (htr : pops.trExtract sd selfS = .ok tr)
    (hfind : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey
      oldSc.ratchetKey.privateKey = .ok (rk1, recvCk))
    (hrc_map : (∃ tr', pops.trExtract sd selfS = .ok tr') →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain)
    (hpa : 2 * pops.callPhys ≤ pa) (hsa : 2 * pops.callSlots ≤ sa)
    (hk30 : ∀ pa2 sa2, pa - 2 * pops.callPhys ≤ pa2 → sa - 2 * pops.callSlots ≤ sa2 →
      IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 30
        [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr]
        (ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
          ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
          ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          VecProtoChainOwn m.Block (ab 0 + 28#64) .full
            (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
          OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
          ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
          ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
          ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗
          ptsToUninit (ab 0 + 200#64) 4 ∗
          RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
          IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
          IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
          ptsToUninit (ab 0 + 292#64) 448 ∗
          CreateChainResultOwn m.Block (ab 0 + 740#64) .full (.ok (rk1, recvCk)) ∗
          ptsToUninit (ab 0 + 812#64) 520 ∗
          SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
          SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗ m.Heap pa2 sa2 ∗ Keep)) :
    IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 5
      [.i64 statePtr, .i64 selfW, .i64 smPtr, .i64 sessType32,
       .i64 receiverPtr, .i64 msgType32, .i64 sretPtr]
      (ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        ptsToUninit (ab 0 + 28#64) 1304 ∗
        SessionStructureOwn m.Block statePtr .full sd ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗ m.Heap pa sa ∗ Keep) := by
  ir_enter
  ir_alloca_split (ab 0 + 28#64), [344, 264, 104, 48, 544]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  ir_call (trFromSessionStateSpec m.Heap m.Block pops.trExtract pops.trSessionAfter
      (ab 0 + 372#64) statePtr sd selfS pa sa pops.callPhys pops.callSlots pops.callStack)
  · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
    rw [htr]; dsimp only [TripleRatchetResultOwn]
    ir_open_inv (reloc_tripleRatchet_word0 m.Block tr (ab 0 + 372#64) (ab 0 + 28#64)
        (ab0_off_bound hab (off := 28) (len := 264) (by omega))) as ⟨w0, tr256, hw0_ne, htr256⟩
    ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      split_ptsTo_256_16x16 (ab 0 + 380#64) tr256 htr256]
    ir_alloca_split (ab 0 + 740#64), [32, 16]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_steps; ir_branch_bv heq
    · exact False.elim (vecNoneNiche_elim hw0_ne heq)
    · ir_enter
      ir_alloca_split (ab 0), [4, 8, 4, 4]
      ir_alloca_split (ab 0 + 28#64), [8, 32, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16, 16, 80]
      ir_alloca_split (ab 0 + 636#64), [8, 8, 4, 1, 3, 80]
      dsimp only [SmUnpacked]
      ir_steps
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      repeat rw [leBytes128_word128_exact (by simp [htr256])]
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        (split_ptsTo_256_16x16 (ab 0 + 36#64) tr256 htr256).symm]
      ir_sep_rw [sepImp_mp (ptsToU64 (ab 0 + 28#64) .full w0 ∗ ptsTo (ab 0 + 36#64) .full tr256)
        (TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr)]
      ir_alloca_reclaim (ab 0 + 372#64), 40, [8, 16, 16]
      ir_alloca_reclaim (ab 0 + 412#64), 128, [16, 16, 16, 16, 16, 16, 16, 16]
      ir_alloca_reclaim (ab 0 + 540#64), 120, [16, 16, 16, 16, 16, 16, 8, 8, 4, 1, 3]
      ir_alloca_reclaim (ab 0 + 660#64), 672, [80, 16, 16, 16, 544]
      ir_alloca_reclaim (ab 0 + 412#64), 920, [128, 120, 672]
      dsimp only [TripleRatchetOwn]; ir_pure_left _
      ir_call (ratchetFindRecvChainKeySpec m.Block (ab 0 + 372#64) (ab 0 + 28#64)
          (smPtr + 0x38#64) .full dqSm tr.ratchet sm.senderRatchetKey pops.callStack)
      · rw [hfind]; dsimp only [FindRecvChainKeyResultOwn]
        ir_exists tail36; ir_pure_left ⟨_, ht36⟩
        ir_steps; ir_branch_bv hne2
        · ir_enter
          ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
            split_ptsTo_36_4_8_4_4_16 (ab 0 + 376#64) tail36 ht36]
          ir_alloca_split (ab 0 + 412#64), [600, 16, 304]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_steps; ir_branch_bv hne1
          · ir_sep_rw [reclaim_ptsTo (p := ab 0 + 396#64) (by simp [ht36] : (tail36.drop 20).length = 16)]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1012#64)
              (show (leBytes128 (word128OfBytesLE (tail36.drop 20) 0)).length = 16 from rfl)]
            ir_alloca_reclaim (ab 0 + 292#64), 1040, [80, 4, 4, 8, 4, 4, 16, 600, 16, 304]
            ir_enter
            dsimp only [RatchetStateOwn]; ir_exists pad4; ir_pure_left ⟨_, hpad4⟩
            rw [hsc]; simp only [BitVec.add_assoc]
            ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
              unfold_optSenderChain_some (ab 0 + 52#64) oldSc]
            have hprb32 := oldSc.ratchetKey.privateKey.bytes.toList_length
            ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
              (ptsTo_split2 (p := ab 0 + 88#64) (dq := .full)
                (bs := oldSc.ratchetKey.privateKey.bytes.toList) (n := 16) (by omega) (by omega))]
            ir_steps; ir_branch_bv htag1
            · exfalso; revert htag1; decide
            · ir_enter
              let rkb := keyToBytes32 tr.ratchet.rootKey
              have hrkb32 : rkb.length = 32 := by simp [rkb, keyToBytes32]
              ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                (ptsTo_split2 (p := ab 0 + 156#64) (dq := .full) (bs := rkb) (n := 16) (by omega) (by omega))]
              ir_alloca_split (ab 0 + 292#64), [448, 72, 216, 16, 16, 16, 16, 240]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              ir_steps
              repeat rw [leBytes128_word128_exact (by simp [hprb32, hrkb32])]
              ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                join_ptsTo_32_16_16 (ab 0 + 1028#64) oldSc.ratchetKey.privateKey.bytes.toList hprb32]
              ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                join_ptsTo_32_16_16 (ab 0 + 88#64) oldSc.ratchetKey.privateKey.bytes.toList hprb32]
              ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                join_ptsTo_32_16_16 (ab 0 + 1060#64) rkb hrkb32]
              ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                ptsTo_zero32_of_two128 (ab 0 + 156#64)]
              ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                (pack_optSenderChain_some_raw (ab 0 + 52#64) oldSc
                  (ab0_off_bound hab (off := 52) (len := 104) (by omega)))]
              ir_sep_rw [show ptsTo (ab 0 + 1028#64) .full oldSc.ratchetKey.privateKey.bytes.toList ⊢
                  PrivateKeyAt (ab 0 + 1028#64) .full oldSc.ratchetKey.privateKey from
                pure_sepConj_intro_left (ab0_off_bound hab (off := 1028) (len := 32) (by omega)) Entails.rfl]
              ir_sep_rw [reclaim_ptsTo (p := ab 0 + 200#64) hpad4]
              ir_call (rootKeyCreateChainSpec m.Heap m.Block pops.createChainEval (ab 0 + 740#64)
                  (ab 0 + 1060#64) (smPtr + 0x38#64) (ab 0 + 1028#64) .full dqSm .full rkb
                  sm.senderRatchetKey oldSc.ratchetKey.privateKey pa1 sa1
                  pops.callPhys pops.callSlots pops.callStack)
              · ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
                rw [hcc1]; dsimp only [PrivateKeyAt]; ir_pure_left _
                ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1028#64) hprb32]
                ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1060#64) hrkb32]
                ir_alloca_reclaim (ab 0 + 812#64), 520, [216, 32, 32, 240]
                dsimp only [CreateChainResultOwn]; ir_pure_left ⟨h740, hrk1⟩
                ir_steps; ir_branch_bv hbit0
                · simp only [BitVec.add_assoc]
                  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                    pack_createChainResult_ok m.Block (ab 0 + 740#64) rk1 recvCk h740 hrk1]
                  exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
                    (hk30 pa2 sa2 (by omega) (by omega))
                · exfalso; revert hbit0; decide
              · exact ⟨rfl, rfl, rfl, rfl, ab0_off_ne_zero hab (off := 1060) (by omega), hrkb32,
                  ab0_off_bound hab (off := 1060) (len := 32) (by omega),
                  by have h8 := ab0_align8 hab (off := 740) (by decide) (by omega); omega,
                  ab0_off_bound hab (off := 740) (len := 72) (by omega), by omega, by omega⟩
          · exfalso; revert hne1; decide
        · exfalso; revert hne2; decide
      · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 372) (len := 40) (by omega)⟩
  · exact ⟨rfl, rfl, hself, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 264) (by omega), by omega, by omega⟩

/-! ## 4. Stage 3: Bug08 No-Eviction DH Ratchet Step (Blocks 30..48 -> 12) -/

private theorem b08_blk46_to_12_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas
      bug08TryDecryptHints.layout.allocaOffs ab)
    (smPtr sretPtr statePtr receiverPtr senderPtr newBuf serPtr rcBuf' : BitVec 64)
    (msgType32 smCtr prevCtr : BitVec 32)
    (tr : TripleRatchet (List (BitVec 8))) (theirEk newPub : PublicKey) (newPriv : PrivateKey)
    (rk2 : List (BitVec 8)) (sendCk recvCk : ChainKey) (rcCap' pa4 sa4 : Nat)
    (hrk2 : rk2.length = 32) (hnb_nz : newBuf ≠ 0#64) (hnb_bnd : newBuf.toNat + 33 ≤ 2 ^ 64)
    (hser_nz : serPtr ≠ 0#64)
    (hlt_cap : tr.ratchet.receiverChains.length < rcCap')
    (hc63' : rcCap' < 2 ^ 63) (h104' : 104 * rcCap' < 2 ^ 63)
    (hbnz' : rcBuf' ≠ 0#64) (hbal' : rcBuf'.toNat % 8 = 0)
    (hbbnd' : rcBuf'.toNat + 104 * rcCap' ≤ 2 ^ 64)
    (hk12 :
      let rs' : RatchetState :=
        { tr.ratchet with
          rootKey := bytesToKey32 rk2
          senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
          receiverChains := tr.ratchet.receiverChains ++ [⟨theirEk, some recvCk, []⟩]
          previousCounter := prevCtr }
      IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 12
        [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
         .i64 smPtr, .i64 (BitVec.zeroExtend 64 msgType32), .i64 sretPtr, .i64 statePtr]
        (ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
          ptsToU32 (ab 0 + 12#64) .full smCtr ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
          ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs' } ∗
          ptsToUninit (ab 0 + 292#64) 368 ∗
          ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
          ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
          ptsToUninit (ab 0 + 692#64) 640 ∗ m.Heap pa4 sa4 ∗ Keep)) :
    let oldChs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
    IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 46
      [.i64 (BitVec.ofNat 64 oldChs.length), .i64 33#64, .i64 newBuf,
       .i32 (word32OfBytesLE (((keyToBytes32 sendCk.key).drop 16).take 4) 0), .i64 serPtr,
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
       .i64 smPtr, .i64 sretPtr, .i64 statePtr]
      (ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap') ∗
        ptsToU64 (ab 0 + 36#64) .full rcBuf' ∗
        ptsToU64 (ab 0 + 44#64) .full (BitVec.ofNat 64 oldChs.length) ∗
        ProtoChainSliceOwn m.Block rcBuf' .full oldChs ∗
        ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * oldChs.length))
          (104 * (rcCap' - oldChs.length)) ∗
        m.Block rcBuf' (104 * rcCap') ∗
        OptProtoChainKeyOwn m.Block (ab 0 + 740#64) .full (some (.ofChainKey recvCk)) ∗
        ptsTo newBuf .full theirEk.serialize ∗ m.Block newBuf 33 ∗
        ptsTo serPtr .full theirEk.serialize ∗ m.Block serPtr 33 ∗
        ptsToU32 (ab 0) .full msgType32 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
        ptsToU32 (ab 0 + 12#64) .full smCtr ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
        ptsToU64 (ab 0 + 20#64) .full senderPtr ∗ ptsToUninit (ab 0 + 52#64) 104 ∗
        ptsTo (ab 0 + 156#64) .full rk2 ∗
        ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (ab 0 + 196#64) .full prevCtr ∗ ptsToUninit (ab 0 + 200#64) 4 ∗
        RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
        IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (ab 0 + 292#64) 448 ∗ ptsToUninit (ab 0 + 772#64) 320 ∗
        ptsTo (ab 0 + 1092#64) .full newPub.bytes.toList ∗
        ptsTo (ab 0 + 1124#64) .full newPriv.bytes.toList ∗
        ptsToUninit (ab 0 + 1156#64) 48 ∗
        ptsTo (ab 0 + 1204#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
        ptsTo (ab 0 + 1220#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
        ptsTo (ab 0 + 1236#64) .full ((keyToBytes32 sendCk.key).drop 20 ++ leBytes32 sendCk.index) ∗
        ptsTo (ab 0 + 1252#64) .full ((keyToBytes32 sendCk.key).take 16) ∗
        ptsToUninit (ab 0 + 1268#64) 64 ∗ m.Heap pa4 sa4 ∗ Keep) := by
  ir_enter
  let oldChs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
  let newRc : ReceiverChain := ⟨theirEk, some recvCk, []⟩
  let newCh : ProtoChainData := ProtoChainData.ofReceiverChain newRc
  have hold_len : oldChs.length = tr.ratchet.receiverChains.length := List.length_map ..
  let elemPtr := rcBuf' + BitVec.ofNat 64 (104 * oldChs.length)
  have helem_bnd : elemPtr.toNat + 104 ≤ 2 ^ 64 := by
    have h1 : 104 * oldChs.length < 2 ^ 64 := by omega
    have h2 : elemPtr.toNat = rcBuf'.toNat + 104 * oldChs.length := by
      dsimp only [elemPtr]; rw [BitVec.toNat_add, ofNat64_toNat h1, Nat.mod_eq_of_lt (by omega)]
    omega
  ir_sep_rw [split_uninit_104_tail rcBuf' oldChs.length rcCap' (by omega) hbbnd']
  ir_open_inv (reloc_optChainKey m.Block .full (some (.ofChainKey recvCk))
    (ab 0 + 740#64) (elemPtr + 72#64) (by bv_omega)) as ⟨ckBs, hckBs⟩
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (ptsTo_split2 (p := ab 0 + 740#64) (dq := .full) (bs := ckBs) (n := 16) (by omega) (by omega))]
  have hmadd_eq : rcBuf' + BitVec.ofNat 64 oldChs.length * BitVec.zeroExtend 64 104#32 = elemPtr := by
    dsimp only [elemPtr]; congr 1; exact mul_104_bv (n := oldChs.length) (by omega)
  ir_steps; rw [hmadd_eq]; ir_steps; ir_branch_bv hz33'
  · exfalso; revert hz33'; decide
  · repeat rw [leBytes128_word128_exact (by simp [hckBs])]
    ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      join_ptsTo_32_16_16 (elemPtr + 72#64) ckBs hckBs]
    ir_sep_rw [sepImp_mp (ptsTo (elemPtr + 72#64) .full ckBs)
      (OptProtoChainKeyOwn m.Block (elemPtr + 72#64) .full (some (.ofChainKey recvCk)))]
    ir_sep_rw [pack_newRecvChain_proto m.Block elemPtr newBuf theirEk recvCk helem_bnd hnb_nz hnb_bnd]
    ir_sep_rw [protoChainSlice_append_singleton m.Block oldChs rcBuf' newCh (by omega)]
    ir_alloca_reclaim (ab 0 + 740#64), 32, [16, 16]
    ir_enter
    have hser33 : theirEk.serialize.length = 33 := by
      unfold PublicKey.serialize; simp [theirEk.bytes.toList_length]
    ir_sep_rw [reclaim_ptsTo (p := serPtr) (n := 33) hser33]
    ir_call (freeBlockNoRefundSpec m.Heap m.Block serPtr 33 pa4 sa4 m.freeStackNeed)
    · ir_steps
      let appendedRcs := tr.ratchet.receiverChains ++ [newRc]
      have happ_map : appendedRcs.map ProtoChainData.ofReceiverChain = oldChs ++ [newCh] := by
        simp [appendedRcs, oldChs, newCh]
      rw [show BitVec.ofNat 64 oldChs.length + OfNat.ofNat 1 = BitVec.ofNat 64 (oldChs.length + 1) by
            bv_omega]
      ir_sep_rw [by
        have h := pack_vecProtoChain m.Block (ab 0 + 28#64) rcBuf' (oldChs ++ [newCh]) rcCap'
          (ab0_off_bound hab (off := 28) (len := 24) (by omega))
          (by simp; omega) (by omega) hc63' h104' hbnz' hbal' hbbnd'
        exact Entails.trans
          (by simpa only [List.length_append, List.length_singleton,
            BitVec.add_assoc, BitVec.reduceAdd] using h)
          (Entails.of_eq (congrArg (VecProtoChainOwn m.Block (ab 0 + 28#64) .full) happ_map.symm))]
      ir_alloca_reclaim (ab 0 + 292#64), 800, [448, 32, 320]
      ir_enter
      let npb := newPub.bytes.toList; let nsb := newPriv.bytes.toList
      let sckb := keyToBytes32 sendCk.key; let rckb := keyToBytes32 recvCk.key
      have hnp32 : npb.length = 32 := newPub.bytes.toList_length
      have hns32 : nsb.length = 32 := newPriv.bytes.toList_length
      have hsck32 : sckb.length = 32 := by simp [sckb, keyToBytes32]
      have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
      ir_sep_rw [ptsTo_split2 (p := ab 0 + 1092#64) (bs := npb) (n := 16) (by omega) (by omega)]
      ir_sep_rw [ptsTo_split2 (p := ab 0 + 1124#64) (bs := nsb) (n := 16) (by omega) (by omega)]
      ir_alloca_split (ab 0 + 52#64), [4, 16, 16, 16, 16, 16, 4, 16]
      ir_alloca_split (ab 0 + 292#64), [80, 16, 16, 16, 16, 16, 208, 16, 16, 400]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_steps
      simp only [zext64_trunc32]
      ir_alloca_reclaim (ab 0 + 292#64), 368, [80, 16, 16, 16, 16, 16, 208]
      repeat rw [leBytes128_word128_exact (by simp [hnp32, hns32, leBytes32])]
      ir_sep_rw [reclaim_ptsTo (p := ab 0) (n := 4) (by rfl : (leBytes32 msgType32).length = 4)]
      ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1092#64) (by simp [hnp32] : (npb.take 16).length = 16)]
      ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1108#64) (by simp [hnp32] : (npb.drop 16).length = 16)]
      ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1124#64) (by simp [hns32] : (nsb.take 16).length = 16)]
      ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1140#64) (by simp [hns32] : (nsb.drop 16).length = 16)]
      ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1204#64)
        (by simp [hrck32, leBytes32] : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16)]
      ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1220#64) (by simp [hrck32] : (rckb.take 16).length = 16)]
      ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1236#64)
        (by simp [hsck32, leBytes32] : (sckb.drop 20 ++ leBytes32 sendCk.index).length = 16)]
      ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1252#64) (by simp [hsck32] : (sckb.take 16).length = 16)]
      ir_alloca_reclaim (ab 0 + 692#64), 640, [400, 16, 16, 16, 16, 48, 16, 16, 16, 16, 64]
      ir_materialize_uninit (ab 0 + 200#64), pad4, hpad4
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        (pack_tripleRatchet_newSc m.Block (ab 0 + 28#64) tr newPub newPriv rk2 sendCk appendedRcs
          prevCtr pad4 (ab0_off_bound hab (off := 28) (len := 264) (by omega)) hrk2 hpad4)]
      exact IRReaches.conseq (by sep_perm) hk12

private theorem b08_blk35_to_12_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas
      bug08TryDecryptHints.layout.allocaOffs ab)
    (smPtr sretPtr statePtr receiverPtr senderPtr : BitVec 64) (dqSm : Dfrac)
    (msgType32 smCtr : BitVec 32)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (theirEk newPub : PublicKey) (newPriv : PrivateKey)
    (rk2 : List (BitVec 8)) (sendCk recvCk : ChainKey) (pa1 sa1 : Nat)
    (hrk2 : rk2.length = 32) (hrcs_le : tr.ratchet.receiverChains.length ≤ 999)
    (hpa1 : pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa1)
    (hsa1 : pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa1)
    (hk12 : ∀ pa4 sa4,
      pa1 - (pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa4 →
      sa1 - (pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa4 →
      let prevCtr := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
      let rs' : RatchetState :=
        { tr.ratchet with
          rootKey := bytesToKey32 rk2
          senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
          receiverChains := tr.ratchet.receiverChains ++ [⟨theirEk, some recvCk, []⟩]
          previousCounter := prevCtr }
      IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 12
        [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
         .i64 smPtr, .i64 (BitVec.zeroExtend 64 msgType32), .i64 sretPtr, .i64 statePtr]
        (ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
          ptsToU32 (ab 0 + 12#64) .full smCtr ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
          ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs' } ∗
          ptsToUninit (ab 0 + 292#64) 368 ∗
          ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
          ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
          ptsToUninit (ab 0 + 692#64) 640 ∗
          PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ m.Heap pa4 sa4 ∗ Keep)) :
    IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 35
      [.i64 smPtr,
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
       .i64 sretPtr, .i64 statePtr]
      (ptsToU32 (ab 0) .full msgType32 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
        ptsToU32 (ab 0 + 12#64) .full smCtr ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
        ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        VecProtoChainOwn m.Block (ab 0 + 28#64) .full
          (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
        ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
        ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗
        ptsToUninit (ab 0 + 200#64) 4 ∗
        RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
        IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (ab 0 + 292#64) 448 ∗
        ptsToU32 (ab 0 + 740#64) .full 0#32 ∗ ptsTo (ab 0 + 744#64) .full rk2 ∗
        ptsTo (ab 0 + 776#64) .full (keyToBytes32 sendCk.key) ∗
        ptsToU32 (ab 0 + 808#64) .full sendCk.index ∗
        ptsToUninit (ab 0 + 812#64) 120 ∗
        ptsTo (ab 0 + 932#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
        ptsToU32 (ab 0 + 948#64) .full (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0) ∗
        ptsTo (ab 0 + 952#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
        ptsToUninit (ab 0 + 968#64) 124 ∗
        ptsTo (ab 0 + 1092#64) .full newPub.bytes.toList ∗
        ptsTo (ab 0 + 1124#64) .full newPriv.bytes.toList ∗
        ptsToUninit (ab 0 + 1156#64) 16 ∗ ptsToUninit (ab 0 + 1172#64) 32 ∗
        ptsTo (ab 0 + 1204#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
        ptsTo (ab 0 + 1220#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
        ptsToUninit (ab 0 + 1236#64) 32 ∗ ptsToUninit (ab 0 + 1268#64) 32 ∗
        ptsToUninit (ab 0 + 1300#64) 32 ∗
        PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ m.Heap pa1 sa1 ∗ Keep) := by
  ir_enter
  let sckb := keyToBytes32 sendCk.key
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    unfold_optSenderChain_some (ab 0 + 52#64) oldSc]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    split_bytes32_4_8_16_4 (ab 0 + 744#64) rk2 hrk2]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    split_ck36_16_4_16 (ab 0 + 776#64) sendCk]
  ir_sep_rw [reclaim_ptsTo (p := ab 0 + 156#64) (n := 32)
    (by decide : (List.replicate 32 0#8).length = 32)]
  ir_alloca_split (ab 0 + 156#64), [4, 8, 16, 4]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd, prevCtr_csinc_eq]
  repeat rw [leBytes128_word128_exact (by simp [hrk2, keyToBytes32, leBytes32])]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (split_bytes32_4_8_16_4 (ab 0 + 156#64) rk2 hrk2).symm]
  ir_call (publicKeySerializeSpec m (smPtr + 0x38#64) dqSm theirEk pa1 sa1) with serPtr serLen
  · dsimp only [BoxSliceRegsOwn]; ir_pure_left ⟨_, hserNz, hserBnd, hserLen⟩
    have hser33 : theirEk.serialize.length = 33 := by
      unfold PublicKey.serialize; simp [theirEk.bytes.toList_length]
    rw [hser33] at hserLen hserBnd
    have hserLen33 : serLen = 33#64 := hserLen
    subst hserLen33
    ir_steps; ir_branch_bv hbit
    · ir_enter; ir_branch_bv hz33
      · exfalso; revert hz33; decide
      · ir_enter
        ir_call rustNoAllocShimSpec
        · ir_steps
          ir_call (tdAllocSpec m.Heap m.Block 33 1
              (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33) m.mallocStackNeed) with newBuf
          · ir_pure_left ⟨hnb_nz, _, hnb_bnd⟩
            ir_steps; ir_branch_bv hnz_b
            · exfalso; rw [beq_iff_eq] at hnz_b; exact hnb_nz hnz_b
            · ir_enter
              rw [hser33]; simp only [Nat.reduceEqDiff, ↓reduceIte]
              ir_call (memcpyUninitSpec .full theirEk.serialize) with _mc
              · ir_steps; ir_enter
                ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                  (pack_ck36_16_4_16 (ab 0 + 932#64) recvCk
                    (ab0_off_bound hab (off := 932) (len := 36) (by omega)))]
                ir_alloca_reclaim (ab 0 + 740#64), 72, [4, 4, 8, 16, 4, 16, 4, 16]
                ir_alloca_split (ab 0 + 740#64), [32, 40]
                ir_call (chainKeyToPbSpec m.Heap m.Block (ab 0 + 740#64) (ab 0 + 932#64) .full
                    recvCk (pa1 - mallocPhysCost 33 - mallocPhysCost 33)
                    (sa1 - mallocSlotsCost 33 - mallocSlotsCost 33) m.mallocStackNeed)
                · let oldChs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
                  let pa3 := pa1 - mallocPhysCost 33 - mallocPhysCost 33 - mallocPhysCost 32
                  let sa3 := sa1 - mallocSlotsCost 33 - mallocSlotsCost 33 - mallocSlotsCost 32
                  let prevCtr := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
                  dsimp only [VecProtoChainOwn]
                  ir_exists rcCap; ir_exists rcBuf
                  ir_pure_left ⟨_, hle_rc, hcap63, h104, hbnz, hbal, hbbnd⟩
                  ir_pure_left _
                  ir_steps
                  let hgo46 := fun rcCap' rcBuf' pa4 sa4 hlt hc63' h104' hbnz' hbal' hbbnd'
                      (hpa4 : pa3 - pops.callPhys ≤ pa4) (hsa4 : sa3 - pops.callSlots ≤ sa4) =>
                    b08_blk46_to_12_ok m F K pops abortPre ab post
                      (PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ Keep) hab smPtr sretPtr
                      statePtr receiverPtr senderPtr newBuf serPtr rcBuf' msgType32 smCtr prevCtr
                      tr theirEk newPub newPriv rk2 sendCk recvCk rcCap' pa4 sa4 hrk2 hnb_nz
                      hnb_bnd hserNz hlt hc63' h104' hbnz' hbal' hbbnd'
                      (IRReaches.conseq (by sep_perm) (hk12 pa4 sa4 (by omega) (by omega)))
                  have hold_len : oldChs.length = tr.ratchet.receiverChains.length := List.length_map ..
                  have h36_n : ab 0 + (OfNat.ofNat 28 + OfNat.ofNat 8) = ab 0 + 36#64 := by bv_omega
                  have h44_n : ab 0 + (OfNat.ofNat 28 + OfNat.ofNat 16) = ab 0 + 44#64 := by bv_omega
                  have h1252_n : ab 0 + (OfNat.ofNat 1236 + OfNat.ofNat 16) = ab 0 + 1252#64 := by bv_omega
                  ir_branch_bv hne_cap
                  all_goals
                    ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                      reclaim_optSenderChain_parts (ab 0 + 52#64) oldSc]
                    ir_sep_rw [reclaim_chainKeyAt (ab 0 + 932#64) recvCk]
                    ir_alloca_reclaim (ab 0 + 772#64), 320, [40, 120, 36, 124]
                    ir_alloca_reclaim (ab 0 + 1156#64), 48, [16, 32]
                    ir_alloca_reclaim (ab 0 + 1268#64), 64, [32, 32]
                  · have hlt_c : tr.ratchet.receiverChains.length < rcCap := by
                      have hne' : oldChs.length ≠ rcCap := fun heq => by
                        simp [oldChs] at heq; simp [heq] at hne_cap
                      simp only [List.length_map] at hle_rc; rw [hold_len] at hne'; omega
                    have hcnz : rcCap ≠ 0 := by omega
                    simp only [hcnz, ↓reduceIte, zext64_trunc32, BitVec.add_assoc, h36_n, h44_n, h1252_n]
                    exact IRReaches.conseq (by dsimp only [oldChs, prevCtr, pa3, sa3, sckb]; sep_perm)
                      (hgo46 rcCap rcBuf pa3 sa3 hlt_c hcap63 h104 hbnz hbal hbbnd (by omega) (by omega))
                  · ir_enter
                    have heq_c : oldChs.length = rcCap := by
                      have hbv : BitVec.ofNat 64 tr.ratchet.receiverChains.length = BitVec.ofNat 64 rcCap := by
                        simpa [List.length_map] using hne_cap
                      have ht := congrArg BitVec.toNat hbv
                      rw [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at ht; omega
                    simp only [BitVec.add_assoc, h36_n, h44_n, h1252_n]
                    have hrcCap_le : rcCap ≤ 1000 := by omega
                    ir_open_inv (open_protoChainSlice_for_grow m.Block oldChs rcBuf rcCap heq_c h104)
                      as ⟨usedBs, B_used, husedLen, hpack_used⟩
                    rw [show ab 0 + OfNat.ofNat 36 = (ab 0 + 28#64) + 8#64 by bv_omega]
                    ir_call (rawVecGrowOneSpec 104 m.Heap m.Block (ab 0 + 28#64) rcBuf rcCap usedBs
                        pa3 sa3 pops.callPhys pops.callSlots pops.callStack)
                    · ir_exists newCap; ir_exists newBuf'; ir_exists pa4; ir_exists sa4
                      ir_pure_left ⟨hgt, hnc63, hnc104, hnb_nz', hnb_al', hnb_bnd', hpa4, hsa4⟩
                      ir_sep_rw [hpack_used newBuf' (by omega)]
                      rw [husedLen, show 104 * newCap - 104 * oldChs.length = 104 * (newCap - oldChs.length) by omega]
                      ir_steps
                      simp only [zext64_trunc32, BitVec.add_assoc, h36_n]
                      exact IRReaches.conseq (by dsimp only [oldChs, prevCtr, pa3, sa3, sckb]; sep_perm)
                        (hgo46 newCap newBuf' pa4 sa4 (by omega) hnc63 hnc104 hnb_nz' hnb_al' hnb_bnd' hpa4 hsa4)
                    · exact ⟨rfl, ab0_align8 hab (by decide) (by omega),
                        ab0_off_bound hab (off := 28) (len := 16) (by omega),
                        by decide, by omega, by omega, by omega, by omega⟩
                · exact ⟨rfl, rfl, ab0_off_bound hab (off := 740) (len := 32) (by omega),
                    by omega, by omega⟩
          · exact ⟨rfl, rfl, by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide,
              by omega, by omega⟩
    · exfalso; revert hbit; decide
  · exact ⟨rfl, by omega, by omega⟩

private theorem b08_blk30_to_12_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas
      bug08TryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr nextPtr : BitVec 64)
    (dqSm dqTape : Dfrac) (tr : TripleRatchet (List (BitVec 8)))
    (oldSc : SenderChain) (rk1 rk2 : List (BitVec 8)) (recvCk sendCk : ChainKey)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (tape : List (BitVec 8)) (pa sa : Nat)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey
      oldSc.ratchetKey.privateKey = .ok (rk1, recvCk))
    (htape32 : 32 ≤ tape.length)
    (hcc2 : ∀ h32 : (tape.take 32).length = 32,
      pops.createChainEval rk1 sm.senderRatchetKey ⟨clampScalar ⟨tape.take 32, h32⟩⟩ = .ok (rk2, sendCk))
    (hrcs_le : tr.ratchet.receiverChains.length ≤ 999)
    (hpa : 2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa)
    (hsa : 2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa)
    (hk12 : ∀ rs' pa' sa',
      bug08EvalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs', recvCk) →
      pa - (2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa' →
      sa - (2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa' →
      IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 12
        [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
         .i64 smPtr, .i64 (BitVec.zeroExtend 64 (msgType32.truncate 32)), .i64 sretPtr, .i64 statePtr]
        (ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
          ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
          ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs' } ∗
          ptsToUninit (ab 0 + 292#64) 368 ∗
          ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
          ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
          ptsToUninit (ab 0 + 692#64) 640 ∗
          SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
          CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
          m.Heap pa' sa' ∗ Keep)) :
    IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 30
      [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr]
      (ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
        ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
        ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        VecProtoChainOwn m.Block (ab 0 + 28#64) .full
          (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        OptSenderChainAt (ab 0 + 52#64) .full (some oldSc) ∗
        ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8) ∗
        ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (ab 0 + 196#64) .full tr.ratchet.previousCounter ∗
        ptsToUninit (ab 0 + 200#64) 4 ∗
        RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
        IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (ab 0 + 292#64) 448 ∗
        CreateChainResultOwn m.Block (ab 0 + 740#64) .full (.ok (rk1, recvCk)) ∗
        ptsToUninit (ab 0 + 812#64) 520 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        CoinsState pl dqTape nextPtr tape ∗ m.Heap pa sa ∗ Keep) := by
  ir_enter
  dsimp only [CreateChainResultOwn, ChainKeyAt]; ir_pure_left ⟨_, hrk1⟩; ir_pure_left _
  let rckb := keyToBytes32 recvCk.key
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    split_bytes32_4_8_16_4 (ab 0 + 744#64) rk1 hrk1]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    split_ck36_16_4_16 (ab 0 + 776#64) recvCk]
  ir_alloca_split (ab 0 + 812#64), [120, 16, 4, 16, 124, 16, 48, 16, 4, 8, 16, 4, 32, 32, 32, 32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  repeat rw [leBytes128_word128_exact (by simp [hrk1, leBytes32])]
  ir_alloca_reclaim (ab 0 + 740#64), 32, [4, 4, 8, 16]
  ir_steps
  ir_alloca_reclaim (ab 0 + 740#64), 32, [16, 16]
  ir_call (coinsFillUninitSpec pl dqTape (ab 0 + 740#64) nextPtr 32 tape)
  · rcases coinsDraw_32_eq htape32 with ⟨hdraw, hmin⟩
    rw [hdraw, hmin]
    have hraw32 : (tape.take 32).length = 32 := by simp [htape32]
    let cl := (clampScalar ⟨tape.take 32, hraw32⟩).toList
    have hcl32 : cl.length = 32 := (clampScalar ⟨tape.take 32, hraw32⟩).toList_length
    ir_sep_rw [ptsTo_split_1_30_1 (ab 0 + 740#64) (tape.take 32) hraw32]
    ir_steps
    simp only [BitVec.add_assoc, and32_0xf8_clamp, bfm32_0_5_clamp]
    ir_sep_rw [clampScalar_merge_1_30_1 (ab 0 + 740#64) (tape.take 32) hraw32]
    ir_sep_rw [ptsTo_split2 (p := ab 0 + 740#64) (bs := cl) (n := 16) (by omega) (by omega)]
    ir_alloca_reclaim (ab 0 + 1268#64), 32, [16, 16]
    simp only [BitVec.add_assoc]
    ir_steps; ir_enter
    ir_alloca_split (ab 0 + 1108#64), [16, 32]
    ir_alloca_reclaim (ab 0 + 1092#64), 32, [16, 16]
    ir_call (privateKeyDerivePubBytesSpec (ab 0 + 1092#64) (ab 0 + 1268#64) .full cl pops.callStack)
    · ir_sep_rw [ptsTo_split2 (p := ab 0 + 1268#64) (bs := cl) (n := 16) (by omega) (by omega)]
      simp only [BitVec.add_assoc]
      ir_steps
      simp only [BitVec.add_assoc]
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        join_ptsTo_32_16_16 (ab 0 + 1268#64) cl hcl32]
      ir_call (x25519Drop32CallSpec pops.callStack (ab 0 + 1268#64) cl)
      · let newPriv : PrivateKey := ⟨clampScalar ⟨tape.take 32, hraw32⟩⟩
        let newPub : PublicKey := ⟨⟨x25519Pubkey cl, hs_x25519Pubkey_len cl⟩⟩
        ir_sep_rw [show ptsTo (ab 0 + 1124#64) .full cl ⊢
            PrivateKeyAt (ab 0 + 1124#64) .full newPriv from
          pure_sepConj_intro_left (ab0_off_bound hab (off := 1124) (len := 32) (by omega)) Entails.rfl]
        ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
          (split_bytes32_4_8_16_4 (ab 0 + 1172#64) rk1 hrk1).symm]
        ir_alloca_reclaim (ab 0 + 740#64), 72, [16, 16, 4, 16, 4, 16]
        ir_steps
        dsimp only [SmUnpacked]
        ir_call (rootKeyCreateChainSpec m.Heap m.Block pops.createChainEval (ab 0 + 740#64)
            (ab 0 + 1172#64) (smPtr + 0x38#64) (ab 0 + 1124#64) .full dqSm .full rk1
            sm.senderRatchetKey newPriv pa sa pops.callPhys pops.callSlots pops.callStack)
        · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
          dsimp only [PrivateKeyAt]; ir_pure_left _
          rw [hcc2 hraw32]
          dsimp only [CreateChainResultOwn, ChainKeyAt]; ir_pure_left ⟨_, hrk2⟩; ir_pure_left _
          ir_steps; ir_branch_bv hne
          · have heval_dh : bug08EvalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape =
                some ({ tr.ratchet with
                  rootKey := bytesToKey32 rk2
                  senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
                  receiverChains := tr.ratchet.receiverChains ++ [⟨sm.senderRatchetKey, some recvCk, []⟩]
                  previousCounter :=
                    if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32 },
                  recvCk) := by
              unfold bug08EvalDhRatchetStep
              rw [hsc]; dsimp only; rw [hcc1]; dsimp only
              simp only [hraw32, ↓reduceDIte]
              dsimp only [newPriv] at *; rw [hcc2 hraw32]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1156#64)
              (by simp [hrck32, leBytes32] : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16)]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1172#64) (n := 32) hrk1]
            have h744 : ab 0 + (OfNat.ofNat 740 + OfNat.ofNat 4) = ab 0 + 744#64 := by bv_omega
            have h776 : ab 0 + (OfNat.ofNat 740 + OfNat.ofNat 36) = ab 0 + 776#64 := by bv_omega
            have h808 : ab 0 + (776#64 + OfNat.ofNat 32) = ab 0 + 808#64 := by bv_omega
            simp only [BitVec.add_assoc, h744, h776, h808]
            refine IRReaches.conseq
              (Entails.trans (by dsimp only [newPub, newPriv, cl, List.Vector.toList]; sep_perm)
                (AtomSep.sepConj_elim_right (ptsTo nextPtr dqTape (tape.take 32)) _))
              (b08_blk35_to_12_ok m F K pops abortPre ab post
                (CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
                  RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗
                  RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
                  RustBoxSliceOwn m.Block (smPtr + 0x28#64) dqSm sm.serialized ∗
                  OptBoxSliceOwn m.Block (smPtr + 0x58#64) dqSm smAddrs ∗
                  ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
                  ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
                  ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
                  ptsTo (smPtr + 0x71#64) dqSm smPad ∗ Keep)
                hab smPtr sretPtr statePtr receiverPtr senderPtr dqSm (msgType32.truncate 32)
                sm.counter tr oldSc sm.senderRatchetKey newPub newPriv rk2 sendCk recvCk pa1 sa1
                hrk2 hrcs_le (by omega) (by omega) fun pa4 sa4 hpa4 hsa4 => ?_)
            exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
              (hk12 _ pa4 sa4 heval_dh (by omega) (by omega))
          · exfalso; revert hne; decide
        · exact ⟨rfl, rfl, rfl, rfl, ab0_off_ne_zero hab (off := 1172) (by omega), hrk1,
            ab0_off_bound hab (off := 1172) (len := 32) (by omega),
            by have h8 := ab0_align8 hab (off := 740) (by decide) (by omega); omega,
            ab0_off_bound hab (off := 740) (len := 72) (by omega), by omega, by omega⟩
      · exact ⟨rfl, hcl32, ab0_off_bound hab (off := 1268) (len := 32) (by omega)⟩
    · exact ⟨rfl, rfl, hcl32, ab0_off_bound hab (off := 1092) (len := 32) (by omega),
        ab0_off_bound hab (off := 1268) (len := 32) (by omega)⟩
  · exact ⟨rfl, rfl, ab0_off_bound hab (off := 740) (len := 32) (by omega)⟩

/-! ## 5. Stage 4: `fmt` + Clean `consume_message_key` + `spqr::recv` (Blocks 12..22 -> 23) -/

private theorem b08_blk20_to_23_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas
      bug08TryDecryptHints.layout.allocaOffs ab)
    (fmtPtr smPtr sretPtr statePtr : BitVec 64) (dqSm : Dfrac)
    (pqrState : List (BitVec 8)) (sm : SignalMessage)
    (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (mkg : MessageKeyGenerator) (pad4 tail52 fmtBytes : List (BitVec 8))
    (spqrOut : Recv) (fmtCap pa2 sa2 : Nat)
    (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0) (hsm24 : smPtr.toNat + 24 ≤ 2 ^ 64)
    (hsm_pqr : sm.pqRatchet.length ≤ 2097152) (hpqr_len : pqrState.length ≤ 300000)
    (hpqr_val : pops.trPqrValid pqrState)
    (hspqr_term : pops.spqrRecvTerminates pqrState sm.pqRatchet)
    (hspqr_ok : recv (spqrDeps F K) (spqrHkdfWith F) pqrState sm.pqRatchet = .ok spqrOut)
    (hp4 : pad4.length = 4) (ht52 : tail52.length = 52)
    (hfmt_le : fmtBytes.length ≤ fmtCap) (hfmt_63 : fmtCap < 2 ^ 63)
    (hfmt_nz : fmtPtr ≠ 0#64) (hfmt_bnd : fmtPtr.toNat + fmtCap ≤ 2 ^ 64)
    (hpa2 : pops.spqrRecvPhys ≤ pa2) (hsa2 : pops.spqrRecvSlots ≤ sa2)
    (hk23 : ∀ (ms : MkgSplit mkg (ab 0 + 372#64)) (spqrCap pa3 sa3 : Nat) (spqrPtr : BitVec 64),
      spqrOut.state.length ≤ spqrCap → spqrCap < 2 ^ 63 → spqrPtr ≠ 0#64 →
      spqrPtr.toNat + spqrCap ≤ 2 ^ 64 →
      pa2 - pops.spqrRecvPhys ≤ pa3 → sa2 - pops.spqrRecvSlots ≤ sa3 →
      IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 23
        [.i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.zeroExtend 64 1#32),
         .i64 ms.ptr, .i64 (BitVec.zeroExtend 64 (word32OfBytesLE ms.pad4 0)),
         .i64 smPtr, .i64 sretPtr, .i64 statePtr]
        (ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 ms.cap) ∗
          RustVecU8Own m.Block (ab 0 + 204#64) .full pqrState ∗
          ptsToUninit (ab 0 + 372#64) 88 ∗ ptsToUninit (ab 0 + 460#64) 280 ∗
          ptsToU64 (ab 0 + 740#64) .full (BitVec.ofNat 64 spqrCap) ∗
          ptsToU64 (ab 0 + 748#64) .full spqrPtr ∗
          ptsToU64 (ab 0 + 756#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
          OptVecU8Own m.Block (ab 0 + 764#64) .full spqrOut.key ∗
          ptsToUninit (ab 0 + 788#64) 304 ∗
          ptsTo (ab 0 + 1092#64) .full ms.q0 ∗ ptsTo (ab 0 + 1108#64) .full ms.q1 ∗
          ptsTo (ab 0 + 1124#64) .full ms.q2 ∗ ptsTo (ab 0 + 1140#64) .full ms.q3 ∗
          ptsToUninit (ab 0 + 1156#64) 176 ∗
          (if ms.cap = 0 then emp else ptsTo ms.ptr .full mkg.seed ∗
            ptsToUninit (ms.ptr + BitVec.ofNat 64 mkg.seed.length) (ms.cap - mkg.seed.length) ∗
            m.Block ms.ptr ms.cap) ∗
          (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
            ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
            m.Block spqrPtr spqrCap) ∗
          SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
          CliHwStorageInv pl ∗ m.Heap pa3 sa3 ∗ Keep)) :
    IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 20
      [.i64 (BitVec.ofNat 64 fmtCap), .i64 smPtr, .i64 fmtPtr,
       .i64 (BitVec.zeroExtend 64 1#32), .i64 sretPtr, .i64 statePtr]
      (ptsToUninit (ab 0 + 12#64) 8 ∗
        RustVecU8Own m.Block (ab 0 + 204#64) .full pqrState ∗
        ptsToU32 (ab 0 + 372#64) .full 1#32 ∗ ptsTo (ab 0 + 376#64) .full pad4 ∗
        RustVecU8Own m.Block (ab 0 + 380#64) .full mkg.seed ∗
        ptsToU32 (ab 0 + 404#64) .full mkg.counter ∗ ptsTo (ab 0 + 408#64) .full tail52 ∗
        ptsToUninit (ab 0 + 460#64) 808 ∗
        ptsToU64 (ab 0 + 1268#64) .full (BitVec.ofNat 64 fmtCap) ∗
        ptsToU64 (ab 0 + 1276#64) .full fmtPtr ∗
        ptsToU64 (ab 0 + 1284#64) .full (BitVec.ofNat 64 fmtBytes.length) ∗
        ptsTo fmtPtr .full fmtBytes ∗
        (if fmtCap = 0 then emp else
          ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗
          m.Block fmtPtr fmtCap) ∗
        ptsToUninit (ab 0 + 1292#64) 40 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗ Keep) := by
  ir_enter
  ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
      RustVecU8Own m.Block (ab 0 + 380#64) .full mkg.seed ⊢ _)
    as ⟨mkgCap, mkgPtr, _, hmkg_le, hmkg_63, hmkg_nz, hmkg_bnd⟩
  let q0 := leBytes64 (BitVec.ofNat 64 mkg.seed.length) ++ leBytes32 mkg.counter ++ tail52.take 4
  let q1 := (tail52.drop 4).take 16
  let q2 := (tail52.drop 20).take 16
  let q3 := tail52.drop 36
  have hq0 : q0.length = 16 := by simp [q0, leBytes64, leBytes32, ht52]
  have hq1 : q1.length = 16 := by simp [q1, ht52]
  have hq2 : q2.length = 16 := by simp [q2, ht52]
  have hq3 : q3.length = 16 := by simp [q3, ht52]
  have hsp_mkg64 : (ptsToU64 (ab 0 + 396#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
      ptsToU32 (ab 0 + 404#64) .full mkg.counter ∗ ptsTo (ab 0 + 408#64) .full tail52) =
      (ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
       ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      split_mkg_tail64 (ab 0 + 396#64) mkg.seed.length mkg.counter tail52 ht52
  have hp4_eq : ptsTo (ab 0 + 376#64) .full pad4 =
      ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0) := ptsTo_eq_u32_of_len4 hp4
  let ms : MkgSplit mkg (ab 0 + 372#64) :=
    { cap := mkgCap, ptr := mkgPtr, pad4, tail52, q0, q1, q2, q3,
      hp4, ht52, hle := hmkg_le, h63 := hmkg_63, hnz := hmkg_nz, hbnd := fun _ => hmkg_bnd,
      hq0, hq1, hq2, hq3,
      hp4_eq := by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hp4_eq,
      hsp64 := by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hsp_mkg64 }
  ir_sep_rw [hsp_mkg64]
  ir_sep_rw [hp4_eq]
  ir_alloca_split (ab 0 + 460#64), [280, 32, 16, 304, 32, 16, 16, 112]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [leBytes128_word128_exact hq0, leBytes128_word128_exact hq1,
      leBytes128_word128_exact hq2, leBytes128_word128_exact hq3]
  have hgo22 : IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 22
      [.i64 smPtr, .i64 (BitVec.zeroExtend 64 1#32), .i64 mkgPtr,
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)), .i64 sretPtr, .i64 statePtr]
      (ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 mkgCap) ∗
        RustVecU8Own m.Block (ab 0 + 204#64) .full pqrState ∗
        ptsToU32 (ab 0 + 372#64) .full 1#32 ∗
        ptsToU32 (ab 0 + 376#64) .full (word32OfBytesLE pad4 0) ∗
        ptsToU64 (ab 0 + 380#64) .full (BitVec.ofNat 64 mkgCap) ∗
        ptsToU64 (ab 0 + 388#64) .full mkgPtr ∗
        ptsTo (ab 0 + 396#64) .full q0 ∗ ptsTo (ab 0 + 412#64) .full q1 ∗
        ptsTo (ab 0 + 428#64) .full q2 ∗ ptsTo (ab 0 + 444#64) .full q3 ∗
        ptsToUninit (ab 0 + 460#64) 280 ∗
        ptsTo (ab 0 + 740#64) .full q0 ∗ ptsTo (ab 0 + 756#64) .full q1 ∗
        ptsToUninit (ab 0 + 772#64) 16 ∗ ptsToUninit (ab 0 + 788#64) 304 ∗
        ptsTo (ab 0 + 1092#64) .full q0 ∗ ptsTo (ab 0 + 1108#64) .full q1 ∗
        ptsTo (ab 0 + 1124#64) .full q2 ∗ ptsTo (ab 0 + 1140#64) .full q3 ∗
        ptsToUninit (ab 0 + 1156#64) 176 ∗
        (if mkgCap = 0 then emp else ptsTo mkgPtr .full mkg.seed ∗
          ptsToUninit (mkgPtr + BitVec.ofNat 64 mkg.seed.length) (mkgCap - mkg.seed.length) ∗
          m.Block mkgPtr mkgCap) ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗ Keep) := by
    ir_enter
    ir_sep_rw [reclaim_ptsTo (p := ab 0 + 396#64) hq0]
    ir_sep_rw [reclaim_ptsTo (p := ab 0 + 412#64) hq1]
    ir_sep_rw [reclaim_ptsTo (p := ab 0 + 428#64) hq2]
    ir_sep_rw [reclaim_ptsTo (p := ab 0 + 444#64) hq3]
    ir_sep_rw [reclaim_ptsTo (p := ab 0 + 740#64) hq0]
    ir_sep_rw [reclaim_ptsTo (p := ab 0 + 756#64) hq1]
    ir_alloca_reclaim (ab 0 + 372#64), 88, [4, 4, 8, 8, 16, 16, 16, 16]
    ir_alloca_reclaim (ab 0 + 740#64), 48, [16, 16, 16]
    dsimp only [CliHwStorageInv, SmUnpacked]
    ir_call (spqrRecvSpec F K pops.trPqrValid pops.spqrRecvTerminates m.Heap m.Block
        (ab 0 + 204#64) smPtr (ab 0 + 740#64) .full dqSm pqrState sm.pqRatchet
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa2 sa2
        pops.spqrRecvPhys pops.spqrRecvSlots pops.callStack)
    · ir_exists pa3; ir_exists sa3; ir_pure_left ⟨hpa3, hsa3⟩
      rw [hspqr_ok]; dsimp only [SpqrRecvResultOwn]; ir_pure_left _
      ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
          RustVecU8Own m.Block (ab 0 + 740#64) .full spqrOut.state ⊢ _)
        as ⟨spqrCap, spqrPtr, _, hspqr_le, hspqr_63, hspqr_nz, hspqr_bnd⟩
      simp only [BitVec.add_assoc, ↓reduceIte]
      ir_steps; ir_branch_bv hneg1
      · exact False.elim (add_one_eq_zero_elim hspqr_63 hneg1)
      · exact IRReaches.conseq (by dsimp only [SmUnpacked, CliHwStorageInv, ms]; sep_perm)
          (hk23 ms spqrCap pa3 sa3 spqrPtr hspqr_le hspqr_63 hspqr_nz hspqr_bnd hpa3 hsa3)
    · exact ⟨rfl, rfl, rfl, ab0_off_ne_zero hab (off := 204) (by omega),
        ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 204) (len := 24) (by omega),
        hsm_nz, hsm_al, hsm24, ab0_off_ne_zero hab (off := 740) (by omega),
        ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 740) (len := 48) (by omega),
        hpqr_len, hpqr_val, hsm_pqr, by rw [hspqr_ok]; rfl, hspqr_term, hpa2, hsa2⟩
  ir_branch_bv hfmtz
  all_goals ir_alloca_reclaim (ab 0 + 1156#64), 176, [112, 8, 8, 8, 40]
  · have hc0 : fmtCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hfmtz)
    subst hc0
    rw [List.eq_nil_of_length_eq_zero (show fmtBytes.length = 0 by omega), ptsTo_nil]
    simp only [↓reduceIte, emp_sepConj]
    exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm) hgo22
  · have hcnz : fmtCap ≠ 0 := by intro h0; subst h0; simp at hfmtz
    simp only [hcnz, ↓reduceIte]
    ir_enter
    ir_sep_rw [reclaim_vec_backing hfmt_le hfmt_bnd]
    ir_call (freeBlockNoRefundSpec m.Heap m.Block fmtPtr fmtCap pa2 sa2 m.freeStackNeed)
    · ir_steps; exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm) hgo22

private theorem b08_blk12_to_23_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas
      bug08TryDecryptHints.layout.allocaOffs ab)
    (hvt : pl.atomAddr bug08FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
      pl.atomAddr bug08FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8)))
    (recvCk : ChainKey) (rs2 : RatchetState) (mkg : MessageKeyGenerator)
    (spqrOut : Recv) (sd1 : ProtoSessionData)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (msgType : MessageType) (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (pa sa : Nat)
    (hmt : msgType32.truncate 8 = messageTypeByte msgType)
    (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0) (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hsm_pqr : sm.pqRatchet.length ≤ 2097152)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hchains : ChainsOk tr.ratchet) (hmfj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hallow_cmk : pops.allowConsumeMk)
    (hcmk_dom : pops.consumeMkDom sm.senderRatchetKey recvCk sm.counter msgType tr.ratchet)
    (hcmk : pops.consumeMkEval F sm.senderRatchetKey recvCk sm.counter msgType tr.ratchet = (.ok mkg, rs2))
    (hspqr_term : pops.spqrRecvTerminates tr.pqrState sm.pqRatchet)
    (hspqr_ok : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut)
    (hpa : pops.callPhys + pops.consumeMkPhys + pops.spqrRecvPhys ≤ pa)
    (hsa : pops.callSlots + pops.consumeMkSlots + pops.spqrRecvSlots ≤ sa)
    (hk23 : ∀ (ms : MkgSplit mkg (ab 0 + 372#64)) (spqrCap pa3 sa3 : Nat) (spqrPtr : BitVec 64),
      spqrOut.state.length ≤ spqrCap → spqrCap < 2 ^ 63 → spqrPtr ≠ 0#64 →
      spqrPtr.toNat + spqrCap ≤ 2 ^ 64 →
      pa - (pops.callPhys + pops.consumeMkPhys + pops.spqrRecvPhys) ≤ pa3 →
      sa - (pops.callSlots + pops.consumeMkSlots + pops.spqrRecvSlots) ≤ sa3 →
      IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 23
        [.i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.zeroExtend 64 1#32),
         .i64 ms.ptr, .i64 (BitVec.zeroExtend 64 (word32OfBytesLE ms.pad4 0)),
         .i64 smPtr, .i64 sretPtr, .i64 statePtr]
        (ptsToU32 (ab 0) .full (msgType32.truncate 32) ∗
          ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
          ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 ms.cap) ∗
          ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
          RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
          IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
          IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
          ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 372#64) 88 ∗
          ptsToUninit (ab 0 + 460#64) 280 ∗
          ptsToU64 (ab 0 + 740#64) .full (BitVec.ofNat 64 spqrCap) ∗
          ptsToU64 (ab 0 + 748#64) .full spqrPtr ∗
          ptsToU64 (ab 0 + 756#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
          OptVecU8Own m.Block (ab 0 + 764#64) .full spqrOut.key ∗
          ptsToUninit (ab 0 + 788#64) 304 ∗
          ptsTo (ab 0 + 1092#64) .full ms.q0 ∗ ptsTo (ab 0 + 1108#64) .full ms.q1 ∗
          ptsTo (ab 0 + 1124#64) .full ms.q2 ∗ ptsTo (ab 0 + 1140#64) .full ms.q3 ∗
          ptsToUninit (ab 0 + 1156#64) 176 ∗
          (if ms.cap = 0 then emp else ptsTo ms.ptr .full mkg.seed ∗
            ptsToUninit (ms.ptr + BitVec.ofNat 64 mkg.seed.length) (ms.cap - mkg.seed.length) ∗
            m.Block ms.ptr ms.cap) ∗
          (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
            ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
            m.Block spqrPtr spqrCap) ∗
          SessionStructureOwn m.Block statePtr .full sd1 ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
          SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
          CliHwStorageInv pl ∗ m.Heap pa3 sa3 ∗ Keep)) :
    IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 12
      [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
       .i64 smPtr, .i64 msgType32, .i64 sretPtr, .i64 statePtr]
      (ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
        ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
        ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
        ptsToUninit (ab 0 + 292#64) 368 ∗
        ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
        ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
        ptsToUninit (ab 0 + 692#64) 640 ∗
        SessionStructureOwn m.Block statePtr .full sd1 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        CliHwStorageInv pl ∗ m.Heap pa sa ∗ Keep) := by
  have _hsym32 : (b08Callees m F K pops abortPre).symAddr 32 = pl.atomAddr bug08FmtVtableAtomId :=
    BitVec.add_zero _
  have hckb32 : (keyToBytes32 recvCk.key).length = 32 := by simp [keyToBytes32]
  ir_enter
  ir_alloca_split (ab 0 + 692#64), [16, 4, 16, 204, 8, 8, 8, 312, 8, 8, 8, 40]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [BitVec.add_assoc, _hsym32, zext64_trunc32]
  repeat rw [leBytes128_word128_exact (by simp [hckb32, leBytes32])]
  rw [show BitVec.zeroExtend 64 ((0x20#32 &&& 0xffff#32) ||| 0x60000000#32) = 0x60000020#64 from rfl,
      show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (pack_ck36_16_4_16 (ab 0 + 692#64) recvCk
      (ab0_off_bound hab (off := 692) (len := 36) (by omega)))]
  ir_call (protocolAddressFmtSpec pl m.Heap m.Block senderPtr (ab 0 + 932#64) (ab 0 + 1268#64)
      (pl.atomAddr bug08FmtVtableAtomId) dqS senderName senderDev32 pa sa
      pops.callPhys pops.callSlots pops.callStack) with rfmt
  · ir_exists pa1; ir_exists sa1; ir_exists fmtBytes; ir_pure_left ⟨hfmt0, hpa1, hsa1⟩
    ir_steps; ir_branch_bv hnz_fmt
    · exfalso; exact absurd hfmt0 (by simpa using hnz_fmt)
    · ir_sep_rw [reclaim_ptsTo (p := ab 0 + 660#64)
        (by simp [hckb32, leBytes32] : ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index).length = 16)]
      ir_sep_rw [reclaim_ptsTo (p := ab 0 + 676#64)
        (by simp [hckb32] : ((keyToBytes32 recvCk.key).take 16).length = 16)]
      ir_alloca_reclaim (ab 0 + 660#64), 32, [16, 16]
      ir_alloca_reclaim (ab 0 + 728#64), 540, [204, 24, 312]
      ir_enter
      ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
          RustVecU8Own m.Block (ab 0 + 1268#64) .full fmtBytes ⊢ _)
        as ⟨fmtCap, fmtPtr, _, hfmt_le, hfmt_63, hfmt_nz, hfmt_bnd⟩
      simp only [↓reduceIte]
      ir_sep_rw [vec_backing_split_ptsTo hfmt_le]
      ir_alloca_reclaim (ab 0 + 292#64), 400, [368, 32]
      ir_alloca_split (ab 0 + 292#64), [80, 88, 232]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_steps
      dsimp only [TripleRatchetOwn, SmUnpacked]; ir_pure_left _
      have habort_eq : RatchetStateOwn m.Block (ab 0 + 28#64) .full tr.ratchet =
          (RatchetStateOwn m.Block (ab 0 + 28#64) .full tr.ratchet ∗
           (if (pops.consumeMkEval F sm.senderRatchetKey recvCk sm.counter msgType tr.ratchet).1 =
               .error .panic then abortPre else emp)) := by
        rw [hcmk]; simp [sepConj_emp]
      ir_sep_rw [habort_eq]
      ir_call (ratchetConsumeMessageKeySpec F m.Heap m.Block abortPre (ab 0 + 372#64) (ab 0 + 28#64)
          (smPtr + 0x38#64) (ab 0 + 692#64) fmtPtr dqSm .full .full tr.ratchet sm.senderRatchetKey
          recvCk sm.counter msgType fmtBytes pa1 sa1 pops.consumeMkPhys pops.consumeMkSlots
          pops.callStack pops.consumeMkEval pops.consumeMkDom)
      · simp only [hcmk, reduceCtorEq, ↓reduceIte, Except.map]
        ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
        dsimp only [ConsumeMessageKeyResultOwn, LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.MessageKeyGenValOwn]
        ir_exists pad4; ir_exists tail52; ir_pure_left ⟨_, _, hp4, ht52⟩
        ir_steps; ir_branch_bv hne2
        · simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_alloca_reclaim (ab 0 + 12#64), 8, [4, 4]
          ir_alloca_reclaim (ab 0 + 460#64), 808, [232, 36, 540]
          exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
            (b08_blk20_to_23_ok m F K pops abortPre ab post
              (ptsToU32 (ab 0) .full (msgType32.truncate 32) ∗
                ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
                ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
                RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
                IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
                IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
                ptsToUninit (ab 0 + 292#64) 80 ∗
                SessionStructureOwn m.Block statePtr .full sd1 ∗
                ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
                ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ Keep)
              hab fmtPtr smPtr sretPtr statePtr dqSm tr.pqrState sm smAddrs smPad
              mkg pad4 tail52 fmtBytes spqrOut fmtCap pa2 sa2
              hsm_nz hsm_al (by omega) hsm_pqr hpqr_len hpqr_val hspqr_term hspqr_ok
              hp4 ht52 hfmt_le hfmt_63 hfmt_nz hfmt_bnd (by omega) (by omega)
              fun ms spqrCap pa3 sa3 spqrPtr hspqr_le hspqr_63 hspqr_nz hspqr_bnd hpa3 hsa3 =>
                IRReaches.conseq (by sep_perm)
                  (hk23 ms spqrCap pa3 sa3 spqrPtr hspqr_le hspqr_63 hspqr_nz hspqr_bnd
                    (by omega) (by omega)))
        · exfalso; revert hne2; decide
      · exact ⟨rfl, rfl, rfl, rfl, by bv_omega, by rw [zext64_trunc32_trunc8]; exact hmt,
          rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 372) (len := 88) (by omega),
          by omega, by omega, rfl, hchains, hmfj, hcmk_dom, by omega, by omega⟩
  · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 932) (len := 24) (by omega),
      ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 1268) (len := 24) (by omega),
      hvt, serviceIdParse_length_le_1048576 hsnd_sid, by omega, by omega⟩

/-! ## 6. Stage 5: `generate_keys` + `verify_mac` + `aes_decrypt` + Update `pqrState` + Epilogue -/

private theorem b08_blk28_to_9_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas
      bug08TryDecryptHints.layout.allocaOffs ab)
    (msgType32 : BitVec 32) (receiverPtr spqrPtr senderPtr sretPtr statePtr outPtr : BitVec 64)
    (oldPqrCap spqrCap ctLen pa6 sa6 : Nat) (oldPqrPtr : BitVec 64) (oldPqrLen : Nat)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (sd1 : ProtoSessionData)
    (spqrSt pt : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hspqr_le : spqrSt.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hpt_lt : pt.length < ctLen) (hct63 : ctLen < 2 ^ 63)
    (hout_nz : outPtr ≠ 0#64) (hout_bnd : outPtr.toNat + ctLen ≤ 2 ^ 64)
    (hpa6 : pops.callPhys ≤ pa6) (hsa6 : pops.callSlots ≤ sa6)
    (hret : (∃ₛ pa7 sa7 : Nat, ⌜pa6 - pops.callPhys ≤ pa7 ∧ sa6 - pops.callSlots ≤ sa7⌝ ∗
        PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full
          { applyTrProto { tr with ratchet := rs2, pqrState := spqrSt } sd1 with
            pendingPreKey := none, pendingKyberPreKey := none } ∗
        m.Heap pa7 sa7 ∗ ptsToUninit (ab 0) 1332 ∗ Keep) ⊢ post []) :
    IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 28
      [.i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.ofNat 64 spqrSt.length),
       .i64 sretPtr, .i64 statePtr]
      (ptsToUninit sretPtr 48 ∗ ptsToU32 (ab 0) .full msgType32 ∗
        ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗ ptsToU64 (ab 0 + 12#64) .full spqrPtr ∗
        ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
        ptsToU64 (ab 0 + 204#64) .full (BitVec.ofNat 64 oldPqrCap) ∗
        ptsToU64 (ab 0 + 212#64) .full oldPqrPtr ∗
        ptsToU64 (ab 0 + 220#64) .full (BitVec.ofNat 64 oldPqrLen) ∗
        IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 372#64) 464 ∗
        ptsTo (ab 0 + 836#64) .full (leBytes64 (BitVec.ofNat 64 ctLen) ++ leBytes64 outPtr) ∗
        ptsToU64 (ab 0 + 852#64) .full (BitVec.ofNat 64 pt.length) ∗
        ptsToUninit (ab 0 + 860#64) 472 ∗
        (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrSt ∗
          ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrSt.length) (spqrCap - spqrSt.length) ∗
          m.Block spqrPtr spqrCap) ∗
        m.Block outPtr ctLen ∗ ptsTo outPtr .full pt ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (ctLen - pt.length) ∗
        SessionStructureOwn m.Block statePtr .full sd1 ∗ m.Heap pa6 sa6 ∗ Keep) := by
  ir_enter
  ir_alloca_split (ab 0 + 292#64), [40, 16, 8, 16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  rw [leBytes128_word128_exact
        (by simp [leBytes64] : (leBytes64 (BitVec.ofNat 64 ctLen) ++ leBytes64 outPtr).length = 16),
      ← ptsToU64_pair_eq (ab 0 + 332#64) (BitVec.ofNat 64 ctLen) outPtr]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (pack_rustVecU8_opt m.Block (ab 0 + 204#64) spqrPtr spqrSt spqrCap
      (ab0_off_bound hab (off := 204) (len := 24) (by omega))
      hspqr_le hspqr_63 hspqr_nz hspqr_bnd)]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (pack_tripleRatchet_parts m.Block (ab 0 + 28#64) tr rs2 spqrSt
      (ab0_off_bound hab (off := 28) (len := 264) (by omega)))]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (pack_rustVecU8_nonempty m.Block (ab 0 + 332#64) outPtr pt ctLen
      (ab0_off_bound hab (off := 332) (len := 24) (by omega))
      hpt_lt hct63 hout_nz hout_bnd)]
  ir_alloca_reclaim (ab 0), 28, [4, 8, 8, 8]
  ir_alloca_reclaim (ab 0 + 356#64), 976, [16, 464, 16, 8, 472]
  ir_enter
  let tr' : TripleRatchet (List (BitVec 8)) := { tr with ratchet := rs2, pqrState := spqrSt }
  ir_open_inv (reloc_vecU8 m.Block .full pt (ab 0 + 332#64) (sretPtr + 8#64) (by bv_omega))
    as [pt24, hpt24]
  ir_open_inv (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_tripleRatchet m.Block .full tr'
    (ab 0 + 28#64) (ab 0 + 372#64) (ab0_off_bound hab (off := 372) (len := 264) (by omega)))
    as [tr264, htr264]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    split_vec24_16_8 (ab 0 + 332#64) pt24 hpt24]
  ir_alloca_split sretPtr, [8, 16, 8, 16]
  ir_alloca_split (ab 0 + 292#64), [16, 8, 16]
  ir_alloca_split (ab 0 + 356#64), [16, 264, 696]
  ir_steps
  rw [leBytes128_word128_exact (by simp [hpt24]),
      show ab 0 + 356#64 + 16#64 = ab 0 + 372#64 by bv_omega]
  ir_call (memcpyUninitSpec .full tr264) with _mc
  · ir_pure_left _
    ir_sep_rw [sepImp_mp (ptsTo (ab 0 + 372#64) .full tr264)
      (TripleRatchetOwn m.Block (ab 0 + 372#64) .full tr')]
    ir_steps
    ir_call (trApplyToSessionStateSpec m.Heap m.Block (ab 0 + 372#64) statePtr tr' sd1 pa6 sa6
        pops.callPhys pops.callSlots pops.callStack)
    · ir_exists pa7; ir_exists sa7; ir_pure_left ⟨hpa7, hsa7⟩
      ir_steps
      ir_call (clearUnackPreKeyMsgSpec m.Heap m.Block statePtr (applyTrProto tr' sd1) pa7 sa7
          m.freeStackNeed) with _cu
      ir_steps
      ir_materialize_uninit (sretPtr + 32#64), pad16, hpad16
      ir_alloca_reclaim (ab 0), 1332, [28, 264, 16, 8, 16, 16, 8, 16, 264, 696]
      ir_sep_rw [pack_pollReady_ok m.Block sretPtr pt pt24 pad16 hsret48 hpt24 hpad16]
      refine IRReaches.conseq (Entails.trans ?_ hret) (by ir_enter; ir_ret)
      refine Entails.trans ?_ (sepExists_intro _ pa7)
      refine Entails.trans ?_ (sepExists_intro _ sa7)
      exact pure_sepConj_intro_left ⟨hpa7, hsa7⟩ (by sep_perm)
    · exact ⟨rfl, rfl, hpa6, hsa6⟩
  · exact ⟨htr264, ab0_off_bound hab (off := 372) (len := 264) (by omega),
      ab0_off_bound hab (off := 28) (len := 264) (by omega)⟩

private theorem b08_blk23_to_9_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug08TryDecryptIR.allocas
      bug08TryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr spqrPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (smPad : List (BitVec 8))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (mkg : MessageKeyGenerator) (ms : MkgSplit mkg (ab 0 + 372#64))
    (spqrOut : Recv) (spqrCap : Nat) (salt : CryptoGames.HKDF.Salt) (pt : List (BitVec 8))
    (pa3 sa3 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsend_nz : senderPtr ≠ 0#64)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad : smPad.length = 7)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_addrs : smAddrs = sm.addresses) (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true)
    (hvm : pops.allowSignalMsgVerifyMac) (hmkg_seed_lt : mkg.seed.length < 2 ^ 61)
    (hspqr_le : spqrOut.state.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hmac_ok : pops.verifyMacEval F sm
      (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
      tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed mkg) salt).macKey = true)
    (haes_ok : aesCbcDecrypt aes256Dec
      (bytesToKey (keyToBytes32 (evalMkgGenerateKeys F (.seed mkg) salt).cipherKey))
      (bytesToBlock (blockToBytesLE (evalMkgGenerateKeys F (.seed mkg) salt).iv))
      sm.ciphertext = some pt)
    (hpa3 : 2 * pops.callPhys + mallocPhysCost sm.ciphertext.length ≤ pa3)
    (hsa3 : 2 * pops.callSlots + mallocSlotsCost sm.ciphertext.length ≤ sa3)
    (hret_ok : ∀ pa' sa',
      pa3 - (2 * pops.callPhys + mallocPhysCost sm.ciphertext.length) ≤ pa' →
      sa3 - (2 * pops.callSlots + mallocSlotsCost sm.ciphertext.length) ≤ sa' →
      (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full
          { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd1 with
            pendingPreKey := none, pendingKyberPreKey := none } ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1332 ∗ Keep) ⊢ post []) :
    IRReaches bug08TryDecryptIR (b08Callees m F K pops abortPre) ab post 23
      [.i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.zeroExtend 64 1#32),
       .i64 ms.ptr, .i64 (BitVec.zeroExtend 64 (word32OfBytesLE ms.pad4 0)),
       .i64 smPtr, .i64 sretPtr, .i64 statePtr]
      (ptsToUninit sretPtr 48 ∗
        ptsToU32 (ab 0) .full (msgType32.truncate 32) ∗
        ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
        ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 ms.cap) ∗
        ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
        RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
        IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 372#64) 88 ∗
        ptsToUninit (ab 0 + 460#64) 280 ∗
        ptsToU64 (ab 0 + 740#64) .full (BitVec.ofNat 64 spqrCap) ∗
        ptsToU64 (ab 0 + 748#64) .full spqrPtr ∗
        ptsToU64 (ab 0 + 756#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
        OptVecU8Own m.Block (ab 0 + 764#64) .full spqrOut.key ∗
        ptsToUninit (ab 0 + 788#64) 304 ∗
        ptsTo (ab 0 + 1092#64) .full ms.q0 ∗ ptsTo (ab 0 + 1108#64) .full ms.q1 ∗
        ptsTo (ab 0 + 1124#64) .full ms.q2 ∗ ptsTo (ab 0 + 1140#64) .full ms.q3 ∗
        ptsToUninit (ab 0 + 1156#64) 176 ∗
        (if ms.cap = 0 then emp else ptsTo ms.ptr .full mkg.seed ∗
          ptsToUninit (ms.ptr + BitVec.ofNat 64 mkg.seed.length) (ms.cap - mkg.seed.length) ∗
          m.Block ms.ptr ms.cap) ∗
        (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
          ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
          m.Block spqrPtr spqrCap) ∗
        SessionStructureOwn m.Block statePtr .full sd1 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        CliHwStorageInv pl ∗ m.Heap pa3 sa3 ∗ Keep) := by
  ir_enter
  ir_open_inv (reloc_optVecU8 m.Block spqrOut.key (ab 0 + 764#64) (ab 0 + 980#64)
      (ab0_off_bound hab (off := 980) (len := 24) (by omega))) as ⟨key24, hkey24⟩
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    split_vec24_16_8 (ab 0 + 764#64) key24 hkey24]
  ir_alloca_split (ab 0 + 372#64), [4, 4, 16, 16, 16, 16, 16]
  ir_alloca_split (ab 0 + 788#64), [192, 16, 8, 88]
  have _ := ms.hq0; have _ := ms.hq1; have _ := ms.hq2; have _ := ms.hq3
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd, zext64_trunc32]
  rw [leBytes128_word128_exact (xs := key24.take 16) (by simp [hkey24]),
      leBytes128_word128_exact ms.hq0, leBytes128_word128_exact ms.hq1,
      leBytes128_word128_exact ms.hq2, leBytes128_word128_exact ms.hq3]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (split_vec24_16_8 (ab 0 + 980#64) key24 hkey24).symm]
  ir_sep_rw [sepImp_mp (ptsTo (ab 0 + 980#64) .full key24)
    (OptVecU8Own m.Block (ab 0 + 980#64) .full spqrOut.key)]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (pack_mkg_val_seed m.Block (ab 0 + 372#64) mkg ms
      (ab0_align8 hab (by decide) (by omega)) (ab0_off_bound hab (off := 372) (len := 88) (by omega)))]
  ir_sep_rw [reclaim_ptsTo (p := ab 0 + 764#64) (by simp [hkey24] : (key24.take 16).length = 16)]
  ir_alloca_split (ab 0 + 788#64), [36, 156]
  ir_alloca_reclaim (ab 0 + 740#64), 84, [8, 8, 8, 16, 8, 36]
  ir_call (mkgGenerateKeysSpec F m.Heap m.Block (ab 0 + 372#64) (ab 0 + 980#64) (ab 0 + 740#64)
      (.seed mkg) spqrOut.key salt pa3 sa3 pops.callStack)
  · ir_exists pa4; ir_exists sa4; ir_pure_left ⟨hpa4, hsa4⟩
    let mks := evalMkgGenerateKeys F (.seed mkg) salt
    dsimp only [MessageKeysAt]; ir_pure_left _
    ir_sep_rw [smUnpacked_to_own m.Block smPtr dqSm sm smAddrs smPad hsm120 hsmPad]
    ir_alloca_split (ab 0 + 372#64), [48, 40]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_steps
    let serA := serializeProtocolAddresses uuidTryParse senderName senderDev32
      recipientName recipientDev32
    rcases td_addr_wit (block := m.Block) (senderPtr := senderPtr) (receiverPtr := receiverPtr)
      (dqS := dqS) (dqR := dqR) (sDev := senderDev32) (rDev := recipientDev32) (sm := sm)
      hsnd_sid hrcp_sid with ⟨hserA_ne, haddr_wit⟩
    ir_call (signalMessageVerifyMacSpec F m.Heap m.Block (ab 0 + 372#64) smPtr senderPtr
        receiverPtr (ab 0 + 260#64) (ab 0 + 228#64) (ab 0 + 772#64) dqSm .full .full .full
        sm smAddrs
        (ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32)
        serA tr.remoteIdentityKey tr.localIdentityKey mks.macKey pa4 sa4
        pops.callPhys pops.callSlots pops.callStack pops.verifyMacEval)
    · ir_exists pa5; ir_exists sa5; ir_pure_left ⟨hpa5, hsa5⟩
      rw [hmac_ok]; simp only [↓reduceIte, ResultNeg2AnyErrOwn]
      ir_exists macPad; ir_pure_left ⟨_, _, hmacPad⟩
      ir_steps; ir_branch_bv hne_mac
      · exfalso; revert hne_mac; decide
      · ir_enter; ir_branch_bv hbit0
        · exfalso; revert hbit0; decide
        · ir_enter
          ir_open_inv (by unfold SignalMessageOwn; exact Entails.rfl :
              SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _) as ⟨smP7, hsm120', hsmP7⟩
          ir_open_inv (expose_box_slice_lt m.Block (smPtr + 0x18#64) dqSm sm.ciphertext)
            as ⟨ctPtr, hct63, hct_nz, hct_lt⟩
          ir_alloca_split (ab 0 + 1156#64), [112, 24, 40]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_steps
          dsimp only [CliHwStorageInv]
          ir_call (aes256CbcDecryptSpec pl m.Heap m.Block (ab 0 + 1268#64) ctPtr (ab 0 + 740#64)
              (ab 0 + 804#64) dqSm .full .full sm.ciphertext (keyToBytes32 mks.cipherKey)
              (blockToBytesLE mks.iv) MAX_MALLOC_REQ pa5 sa5
              m.mallocStackNeed m.freeStackNeed pops.callStack)
          · ir_exists pa6; ir_exists sa6; ir_pure_left ⟨hpa6, hsa6⟩
            ir_sep_rw [repack_sm_after_aes m.Block smPtr ctPtr dqSm sm smAddrs smP7 hsm120' hsmP7]
            ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
              reclaim_messageKeys_84_at (ab 0 + 740#64) mks]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1092#64) ms.hq0]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1108#64) ms.hq1]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1124#64) ms.hq2]
            ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1140#64) ms.hq3]
            ir_alloca_reclaim (ab 0 + 372#64), 452, [8, 1, 39, 40, 280, 84]
            ir_alloca_reclaim (ab 0 + 824#64), 444, [156, 24, 88, 16, 16, 16, 16, 112]
            ir_alloca_reclaim (ab 0 + 372#64), 896, [452, 444]
            dsimp only [AesCbcDecResultOwn]; rw [haes_ok]; dsimp only
            rw [AtomSep.sepExists_sepConj_left]; ir_exists outPtr; ir_pure_left ⟨hout_nz, hpt_lt⟩
            ir_steps; ir_branch_bv hneg1
            · exact False.elim (add_one_eq_zero_elim hct63 hneg1)
            · ir_enter
              ir_open_inv (aes_out_va_bound hpt_lt hct63) as hout_bnd
              ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
                  RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ⊢ _)
                as ⟨oldPqrCap, oldPqrPtr, _, holdPqr_le, holdPqr_63, holdPqr_nz, holdPqr_bnd⟩
              simp only [↓reduceIte]
              ir_sep_rw [ptsToU64_pair_eq (ab 0 + 1268#64) (BitVec.ofNat 64 sm.ciphertext.length) outPtr]
              ir_alloca_split (ab 0 + 372#64), [464, 16, 8, 408]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              ir_steps
              rw [leBytes128_word128_exact
                (by simp [leBytes64] :
                  (leBytes64 (BitVec.ofNat 64 sm.ciphertext.length) ++ leBytes64 outPtr).length = 16)]
              have hblk28 :=
                b08_blk28_to_9_ok m F K pops abortPre ab post
                  (ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
                    ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
                    SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
                    AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗ Keep)
                  hab (msgType32.truncate 32) receiverPtr spqrPtr senderPtr sretPtr statePtr outPtr
                  oldPqrCap spqrCap sm.ciphertext.length pa6 sa6 oldPqrPtr tr.pqrState.length
                  tr rs2 sd1 spqrOut.state pt hsret48 hspqr_le hspqr_63 hspqr_nz hspqr_bnd
                  hpt_lt hct63 hout_nz hout_bnd (by omega) (by omega)
                  (sepExists_elim fun pa7 => sepExists_elim fun sa7 =>
                    pure_sepConj_elim_left fun ⟨hpa7, hsa7⟩ =>
                      Entails.trans (by dsimp only [CliHwStorageInv]; sep_perm)
                        (hret_ok pa7 sa7 (by omega) (by omega)))
              ir_branch_bv holdz
              all_goals ir_alloca_reclaim (ab 0 + 860#64), 472, [408, 16, 8, 40]
              · have hc0 : oldPqrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using holdz)
                subst hc0; simp only [↓reduceIte, emp_sepConj]
                exact IRReaches.conseq (by sep_perm) hblk28
              · have hcnz : oldPqrCap ≠ 0 := by intro h0; subst h0; simp at holdz
                simp only [hcnz, ↓reduceIte]
                ir_enter
                ir_sep_rw [reclaim_vec_backing holdPqr_le holdPqr_bnd]
                ir_steps
                ir_call (freeBlockNoRefundSpec m.Heap m.Block oldPqrPtr oldPqrCap pa6 sa6 m.freeStackNeed)
                · ir_steps; exact IRReaches.conseq (by sep_perm) hblk28
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [keyToBytes32],
              by simp [blockToBytesLE], hct63, hsm_ct, hct_lt, by omega, by omega⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 372) (len := 48) (by omega),
        ab0_off_bound hab (off := 772) (len := 32) (by omega),
        hsm_ser_lo, hsm_ser_hi, hsm_addrs,
        ⟨fun h => absurd h hsend_nz, fun h => absurd h hserA_ne⟩, by omega, by omega⟩
  · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 88) (by omega),
      ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 980) (len := 24) (by omega),
      ab0_off_bound hab (off := 740) (len := 84) (by omega),
      hsalt, (fun _ h => nomatch h), (fun _ h => by injection h with hg; subst hg; exact hmkg_seed_lt)⟩

end StageHelpers

/-! ## 7. Headline `AbiCallOk` Theorem (`bug08_try_decrypt_dh_ok`) -/

private theorem evalDhRatchetStep_eq_bug08 (pops : CliProtocolModelOps) (rs : RatchetState)
    (theirEk : PublicKey) (tape : List (BitVec 8)) (hevict : pops.dhRatchetEvict = false) :
    evalDhRatchetStep pops rs theirEk tape = bug08EvalDhRatchetStep pops rs theirEk tape := by
  unfold evalDhRatchetStep bug08EvalDhRatchetStep
  cases rs.senderChain with
  | none => rfl
  | some oldSc =>
    dsimp only
    cases pops.createChainEval (keyToBytes32 rs.rootKey) theirEk oldSc.ratchetKey.privateKey with
    | error _ => rfl
    | ok p1 =>
      rcases p1 with ⟨rk1, recvCk⟩; dsimp only
      by_cases h32 : (tape.take 32).length = 32
      · simp only [h32, ↓reduceDIte]
        cases pops.createChainEval rk1 theirEk ⟨clampScalar ⟨tape.take 32, h32⟩⟩ with
        | error _ => rfl
        | ok p2 =>
          rcases p2 with ⟨rk2, sendCk⟩; dsimp only
          simp only [hevict, Bool.false_eq_true, ↓reduceIte]
      · simp only [h32, ↓reduceDIte]

private theorem b08_td_ir_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp)
    (hvt : pl.atomAddr bug08FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
      pl.atomAddr bug08FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hafter : pops.trSessionAfter sd = { sd with receiverChains := [] } ∨
      pops.trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] })
    (hevict : pops.dhRatchetEvict = false)
    (hpred : pops.tryDecryptPred sd sm msgType
        senderName (senderDev32.truncate 8) recipientName (recipientDev32.truncate 8) tape →
      Bug08TryDecryptDhPre F K pops sd sm msgType
        senderName (senderDev32.truncate 8) recipientName (recipientDev32.truncate 8) tape)
    (hcommit : pops.commitSpqrState = true := by rfl) :
    VDec.IR.IRFnOkAllocaBoundsMod16 bug08TryDecryptHints.layout.allocaOffs
      bug08TryDecryptIR (b08Callees m F K pops abortPre)
      (abiCallSpec 7 0
        (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
          smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
          senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)) := by
  intro ab args hab
  rw [b08_allocas_eq]
  cases hpk : VDec.Lift.packArgsAux {} 0 7 args with
  | none =>
    dsimp only [abiCallSpec, VDec.Lift.abiCallPre]; rw [hpk]; dsimp only [Option.elim]
    ir_pure_left hf; exact False.elim hf
  | some rb =>
    rcases packArgsAux_eq_some_7 args rb hpk with
      ⟨v0, v1, v2, v3, v4, v5, v6, rfl, rx0, rx1, rx2, rx3, rx4, rx5, rx6⟩
    dsimp only [abiCallSpec, VDec.Lift.abiCallPre]; rw [hpk]
    dsimp only [Option.elim, tryDecryptWithStateSpec]
    ir_pure_left ⟨h0, h1, h2, h3, h4, h5, h6, _, _, hsret48, _, _, hsend_nz, _, _, _, hsm_nz, hsm_al,
        hsm_addrs, hbd, hpred_in, hpa_tot, hsa_tot⟩
    rw [rx0] at h0; rw [rx1] at h1; rw [rx2] at h2; rw [rx3] at h3
    rw [rx4] at h4; rw [rx5] at h5; rw [rx6] at h6
    clear rx0 rx1 rx2 rx3 rx4 rx5 rx6
    subst v0; subst v1; subst v2; subst v3; subst v4; subst v6
    rcases hbd with ⟨hlik_len, hrik_len, _, hsnd_sid, hrcp_sid, hsm_ser_lo, hsm_ser_hi, hsm_pqr, hsm_ct, htr_all⟩
    rcases hpred hpred_in with ⟨localIk, remoteIk, tr, oldSc, rk1, rk2, recvCk, sendCk, rs1, rs2, mkg,
      spqrOut, salt, pt, hlik_ok, hrem_ne, hrik_ok, htr_ok, hfind_ok, hsc_ok, hcc1_ok,
      htape32, hcc2_ok, hdh_eval, hchains1, hcmk_ok, hmkg_lt, hspqr_term, hspqr_ok, hsalt,
      hmac_8, haes_ok⟩
    have hdh_ok : bug08EvalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs1, recvCk) := by
      rw [← evalDhRatchetStep_eq_bug08 pops tr.ratchet sm.senderRatchetKey tape hevict]; exact hdh_eval
    have hmac_ok : pops.verifyMacEval F sm
        (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
        tr.remoteIdentityKey tr.localIdentityKey
        (evalMkgGenerateKeys F (.seed mkg) salt).macKey = true := by
      rw [serAddrs_trunc8_eq]; exact hmac_8
    have hself_eq : isSameAccountBool localIk recipientName remoteIk senderName =
        evalIsSelfSend sd recipientName senderName := by
      unfold evalIsSelfSend; rw [hlik_ok, hrem_ne]; simp [hrik_ok]
    have heval : evalTryDecryptWithStateGen F K pops sd sm msgType senderName senderDev32
        recipientName recipientDev32 tape =
        .ok (pt, { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd with
                   pendingPreKey := none, pendingKyberPreKey := none }, tr.remoteIdentityKey) := by
      unfold evalTryDecryptWithStateGen
      rw [← hself_eq]; dsimp only; rw [htr_ok]; dsimp only; rw [hfind_ok]; dsimp only
      rw [hdh_eval]; dsimp only
      simp only [hcmk_ok, hspqr_ok, hsalt, hmac_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        haes_ok, hcommit]
    have hpan : (evalTryDecryptWithStateGen F K pops sd sm msgType
        senderName senderDev32 recipientName recipientDev32 tape).isPanic = false := by
      rw [heval]; rfl
    rw [hpan]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
    ir_open_inv (by unfold SignalMessageOwn; exact Entails.rfl :
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _) as ⟨smPad, hsm120, hsmPad⟩
    rcases htr_all _ tr htr_ok with
      ⟨hrc_map, _, hmfj_fn, _, hpqr_len, hpqr_val, hrcs_le, _, _, _, hvm, _, hallow_cmk, _, hcmk_dom_dh⟩
    have hmfj : tr.ratchet.maxForwardJumps ≤ 25000 := hmfj_fn hself_eq
    unfold tryDecryptPhysCost at hpa_tot
    unfold tryDecryptSlotsCost at hsa_tot
    have hmt_zext : (BitVec.zeroExtend 64 (v5.truncate 32)).truncate 8 = messageTypeByte msgType := by
      rw [zext64_trunc32_trunc8]; exact h5
    let tailP : List VDec.IR.Val → SepProp := fun retVals =>
      VDec.Lift.abiCallPost
        (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
          smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
          senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)
        [.i64 sretPtr, .i64 statePtr, .i64 senderPtr, .i64 receiverPtr, .i64 smPtr, .i64 v5, .i64 sessType] 0 retVals ∗
      ptsToUninit (ab 0) 1332
    have htail_ret : ∀ pa' sa',
        physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa' →
        slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa' →
        (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
          SessionStructureOwn m.Block statePtr .full
            { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } (pops.trSessionAfter sd) with
              pendingPreKey := none, pendingKyberPreKey := none } ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
          SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
          CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1332 ∗
          CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32)) ⊢ tailP [] := by
      intro pa' sa' hpa' hsa'
      dsimp only [tailP, abiCallPost, tryDecryptWithStateSpec]
      rw [heval]; dsimp only
      rw [applyTrProto_trSessionAfter_eq { tr with ratchet := rs2, pqrState := spqrOut.state } sd hafter]
      refine Entails.trans (by sep_perm : _ ⊢
        (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
          SessionStructureOwn m.Block statePtr .full
            { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd with
              pendingPreKey := none, pendingKyberPreKey := none } ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
          SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
          CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
          CliHwStorageInv pl ∗ m.Heap pa' sa') ∗ ptsToUninit (ab 0) 1332) (sepConj_mono_left _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ pa')
      refine Entails.trans ?_ (sepExists_intro _ sa')
      refine Entails.trans ?_ (sepExists_intro _ (nextPtr + 32#64))
      refine Entails.trans ?_ (sepExists_intro _ (tape.drop 32))
      exact pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl
    refine IRReaches.change_tailPost_of_noTailCall (tailPost1 := tailP) (by decide) ?_
    refine IRReaches.conseq (by sep_perm)
      (b08_blk0_to_5_ok m F K pops abortPre ab tailP _ hab sretPtr statePtr senderPtr receiverPtr smPtr v5 sessType
        dqS dqR sd localIk remoteIk senderName senderDev32 recipientName recipientDev32
        hlik_len hrik_len hlik_ok hrem_ne hrik_ok fun selfW hself => ?_)
    refine IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
      (b08_blk5_to_30_ok m F K pops abortPre ab tailP _ hab statePtr selfW smPtr
        (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr
        (BitVec.zeroExtend 64 (v5.truncate 32)) sretPtr senderPtr
        dqSm sd (isSameAccountBool localIk recipientName remoteIk senderName)
        tr oldSc rk1 recvCk sm smAddrs smPad physAvail slotsAvail
        hself htr_ok hfind_ok hsc_ok hcc1_ok (fun _ => hrc_map)
        (by clear * - hpa_tot; omega) (by clear * - hsa_tot; omega) fun pa2 sa2 hpa2 hsa2 => ?_)
    refine IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
      (b08_blk30_to_12_ok m F K pops abortPre ab tailP _ hab
        (BitVec.zeroExtend 64 (v5.truncate 32)) smPtr sretPtr statePtr receiverPtr senderPtr nextPtr
        dqSm dqTape tr oldSc rk1 rk2 recvCk sendCk sm smAddrs smPad tape pa2 sa2
        hsc_ok hcc1_ok htape32 hcc2_ok hrcs_le
        (by clear * - hpa_tot hpa2; omega) (by clear * - hsa_tot hsa2; omega) fun rs1' pa3 sa3 hdh' hpa3 hsa3 => ?_)
    have hrs1_eq : rs1' = rs1 :=
      (Prod.mk.inj (Option.some.inj (hdh'.symm.trans hdh_ok))).1
    rcases hrs1_eq with rfl
    have hmfj1 : rs1'.maxForwardJumps ≤ 25000 := by
      unfold bug08EvalDhRatchetStep at hdh_ok
      rw [hsc_ok] at hdh_ok; dsimp only at hdh_ok; rw [hcc1_ok] at hdh_ok; dsimp only at hdh_ok
      have hraw32 : (tape.take 32).length = 32 := by simp [htape32]
      simp only [hraw32, ↓reduceDIte] at hdh_ok
      rw [hcc2_ok hraw32] at hdh_ok
      rw [← (Prod.mk.inj (Option.some.inj hdh_ok)).1]; exact hmfj
    rw [zext64_trunc32]
    refine IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
      (b08_blk12_to_23_ok m F K pops abortPre ab tailP _ hab hvt
        (BitVec.zeroExtend 64 (v5.truncate 32)) smPtr sretPtr statePtr receiverPtr senderPtr
        dqS dqR dqSm { tr with ratchet := rs1' } recvCk rs2 mkg spqrOut (pops.trSessionAfter sd)
        sm smAddrs smPad msgType senderName senderDev32 recipientName recipientDev32 pa3 sa3
        hmt_zext hsm_nz hsm_al hsm120 hsnd_sid hsm_pqr hpqr_len hpqr_val hchains1 hmfj1
        hallow_cmk (hcmk_dom_dh hfind_ok rs1' recvCk msgType hdh_eval) hcmk_ok
        hspqr_term hspqr_ok (by clear * - hpa_tot hpa2 hpa3; omega) (by clear * - hsa_tot hsa2 hsa3; omega)
        fun ms spqrCap pa4 sa4 spqrPtr hspqr_le hspqr_63 hspqr_nz hspqr_bnd hpa4 hsa4 => ?_)
    exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
      (b08_blk23_to_9_ok m F K pops abortPre ab tailP
        (CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32)) hab
        (BitVec.zeroExtend 64 (v5.truncate 32)) smPtr sretPtr statePtr receiverPtr senderPtr spqrPtr
        dqS dqR dqSm tr rs2 (pops.trSessionAfter sd) sm smAddrs smPad
        senderName senderDev32 recipientName recipientDev32
        mkg ms spqrOut spqrCap salt pt pa4 sa4
        hsret48 hsend_nz hsm120 hsmPad hsm_ser_lo hsm_ser_hi hsm_addrs hsm_ct hsnd_sid hrcp_sid
        hvm hmkg_lt hspqr_le hspqr_63 hspqr_nz hspqr_bnd hsalt hmac_ok haes_ok
        (by clear * - hpa_tot hpa2 hpa3 hpa4; omega) (by clear * - hsa_tot hsa2 hsa3 hsa4; omega)
        fun pa' sa' hpa' hsa' =>
          htail_ret pa' sa'
            (by clear * - hpa_tot hpa2 hpa3 hpa4 hpa'; unfold tryDecryptPhysCost; omega)
            (by clear * - hsa_tot hsa2 hsa3 hsa4 hsa'; unfold tryDecryptSlotsCost; omega))

public section

/-- End-to-end AAPCS64 contract for Bug08's mutated `try_decrypt_with_state<Coins>` on the
no-eviction DH-ratchet path (`Bug08TryDecryptDhPre`). -/
theorem bug08_try_decrypt_dh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hcode_td : ctx ⊢ CodeAtomLoaded bug08TryDecryptAtom pl)
    (hcode_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hcode_coins : ctx ⊢ CoinsCodeCtx pl)
    (hrtPl : RuntimePlacement pl)
    (hcoinsPl : CoinsPlacement pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hvt : pl.atomAddr bug08FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
      pl.atomAddr bug08FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id)
    (hno_ven_td : ∀ off, pl.veneerAt bug08TryDecryptAtom.id off = none)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hafter : pops.trSessionAfter sd = { sd with receiverChains := [] } ∨
      pops.trSessionAfter sd = { sd with receiverChains := [], pqRatchetState := [] })
    (hevict : pops.dhRatchetEvict = false)
    (hpred : pops.tryDecryptPred sd sm msgType
        senderName (senderDev32.truncate 8) recipientName (recipientDev32.truncate 8) tape →
      Bug08TryDecryptDhPre F K pops sd sm msgType
        senderName (senderDev32.truncate 8) recipientName (recipientDev32.truncate 8) tape)
    (hmlkem : pops.allowMlKem := by trivial)
    (hcommit : pops.commitSpqrState = true := by rfl) :
    AbiCallOk onExit (pl.atomAddr bug08TryDecryptAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
        smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
        senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) :=
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    bug08TryDecryptAtom bug08TryDecryptMachCFG bug08TryDecryptHints
    bug08TryDecryptIR (b08Callees m F K pops abortPre)
    (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
      smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
      senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)
    7 0 (b08Mcs m pops)
    hcode_td bug08TryDecrypt_decompiled bug08TryDecrypt_all64
    rfl rfl rfl (by dsimp [tryDecryptWithStateSpec, tryDecryptStackNeed, bug08TryDecryptHints, b08Mcs, tdMcsBase]; omega)
    {}
    (b08_callees_ok m F K pops abortPre hcode_mc hcode_coins hrtPl hcoinsPl hsym_mc hno_ven_td
      hrt hm pext hfmt_ok hmlkem)
    (b08_td_ir_ok m F K pops abortPre hvt sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32 recipientName
      recipientDev32 tape physAvail slotsAvail hafter hevict hpred hcommit)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp [b08Mcs, tdMcsBase]; omega))

end

end BugInjection.Proofs.Computational.SynSkipKey.Bug08TryDecrypt
