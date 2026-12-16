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
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynSkipKey.Bug15MkClone -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMk -- proof-setup: allow-public-import
import ProofLib.VDec
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecryptDecomp
import BugInjection.Proofs.Computational.SynSkipKey.VDecTryDecryptKit

/-!
# VDec Proof for `SynSkipKey/Bug15` (`try_decrypt_with_state<Coins>`, Skipped-Key-Hit Path)

Proves `bug15_try_decrypt_hit_ok`: Bug15's mutated `try_decrypt_with_state<Coins>` on the hit
path (`sm.counter < ck.index`, `rc.messageKeys = mk0 :: mksTail`, `spqrOut.state = tr.pqrState`)
against `RatchetTryDecrypt0.tryDecryptWithStateSpec` via `Bug15TryDecryptDecomp` and
`Bug15ConsumeMk.bug15_consume_mk_hit_ok`.
-/

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecrypt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiCallOk emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64
  ptsToUninit emp_sepConj sepConj_emp sepConj_mono_left pure_sepConj_elim_left
  pure_sepConj_intro_left sepExists_intro sepExists_elim sepImp_mp ptsTo_nil
)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey IdentityKey ChainKey ReceiverChain RatchetState TripleRatchet
  SignalMessage MessageType MessageKeyGenerator aesCbcDecrypt
)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (MlKem Recv spqrDeps spqrHkdfWith recv recvKeyToSalt?)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (AesCbcDecResultOwn aes256CbcDecryptSpec)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  messageTypeByte vecNoneNicheWord ResultNeg2AnyErrOwn RustVecU8Own OptVecU8Own PublicKeyAt
  IdentityKeyAt ChainKeyAt RatchetStateOwn TripleRatchetOwn TripleRatchetResultOwn
  ProtoSessionData SessionStructureOwn ProtocolAddressOwn SignalMessageOwn
)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (findReceiverChainIndexSpec)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey serializeProtocolAddresses LocalIkResultOwn RemoteIkResultOwn
  FindRecvChainKeyResultOwn MessageKeysAt SpqrRecvResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool identityKeyIsSameAccountSpec signalMessageVerifyMacSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateLocalIkSpec sessionStateRemoteIkSpec clearUnackPreKeyMsgSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  evalMkgGenerateKeys applyTrProto mkgGenerateKeysSpec ratchetFindRecvChainKeySpec
  trFromSessionStateSpec trApplyToSessionStateSpec spqrRecvSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (protocolAddressFmtSpec)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp ofNat64_eq_zero_iff ptsToU64_pair_eq reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (leBytes128_word128_exact)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (ProtocolAddrFmtOk)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (serviceIdParse_length_le_1048576)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (
  evalIsSelfSend evalTryDecryptWithStateGen applyTrProto_trSessionAfter_eq
  tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed tryDecryptWithStateSpec
)
open BugInjection.Proofs.Computational.SynSkipKey.VDecTryDecryptKit
open BugInjection.Proofs.Computational.SynSkipKey.Bug15MkClone (
  bug15MkCloneAtom bug15MkCloneStackNeed
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15ConsumeMk (
  bug15ConsumeMkAtom bug15FindRecvChainIdxAtomId bug15ConsumeMkStackNeed
  bug15ConsumeMkHitSpec bug15_consume_mk_hit_ok
)
open BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecryptDecomp (
  bug15TryDecryptMachCFG bug15TryDecryptHints bug15TryDecryptIR
  bug15TryDecrypt_decompiled bug15TryDecrypt_all64
)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok CalleeEnv IRReaches allocasUninit)
open VDec.Lift (
  abiCallSpec abiCallSpecSret abiCallPost calleeEnvOfList calleeEntryOk_abi_sret
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
)

public section

abbrev bug15TryDecryptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsc0EQJte0mPO_21libsignal_cli_ratchet5CoinsEB1mAtom

abbrev bug15FmtVtableAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161AtomId

/-- Skipped-key-hit precondition under which Bug15's `try_decrypt_with_state<Coins>` executes
its straight-line 19-block hit path (reusing the cached seed via `Bug15ConsumeMk` and skipping
`pqr_state` update since `sm.counter < ck.index` and `spqrOut.state = tr.pqrState`). -/
@[expose] def Bug15TryDecryptHitPre
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev : BitVec 8)
    (recipientName : List (BitVec 8)) (recipientDev : BitVec 8) : Prop :=
  ∃ (localIk remoteIk : IdentityKey) (tr : TripleRatchet (List (BitVec 8)))
    (ck : ChainKey) (idx : Nat) (rc : ReceiverChain)
    (mk0 : MessageKeyGenerator) (mksTail : List MessageKeyGenerator)
    (spqrOut : Recv) (salt : CryptoGames.HKDF.Salt) (pt : List (BitVec 8)),
    decodeIdentityKey sd.localIdentityPublic = .ok localIk ∧
    sd.remoteIdentityPublic.isEmpty = false ∧
    decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk ∧
    pops.trExtract sd (isSameAccountBool localIk recipientName remoteIk senderName) = .ok tr ∧
    (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some (some ck) ∧
    sm.counter < ck.index ∧
    tr.ratchet.receiverChains.findIdx? (fun c => c.senderRatchetKey == sm.senderRatchetKey) = some idx ∧
    tr.ratchet.receiverChains[idx]? = some rc ∧
    rc.messageKeys = mk0 :: mksTail ∧
    mk0.counter = sm.counter ∧
    1 ≤ mk0.seed.length ∧ mk0.seed.length ≤ MAX_MALLOC_REQ ∧
    mallocPhysCost mk0.seed.length ≤ pops.consumeMkPhys ∧
    mallocSlotsCost mk0.seed.length ≤ pops.consumeMkSlots ∧
    pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet = (.ok mk0, tr.ratchet) ∧
    pops.spqrRecvTerminates tr.pqrState sm.pqRatchet ∧
    recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut ∧
    recvKeyToSalt? spqrOut.key = some salt ∧
    spqrOut.state = tr.pqrState ∧
    pops.verifyMacEval F sm
      (serializeProtocolAddresses uuidTryParse senderName (senderDev.zeroExtend 32)
        recipientName (recipientDev.zeroExtend 32))
      tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed mk0) salt).macKey = true ∧
    aesCbcDecrypt aes256Dec
      (bytesToKey (keyToBytes32 (evalMkgGenerateKeys F (.seed mk0) salt).cipherKey))
      (bytesToBlock (blockToBytesLE (evalMkgGenerateKeys F (.seed mk0) salt).iv))
      sm.ciphertext = some pt

end

/-! ## 1. Callee Environment, `CalleeAbiEnv`, & Alloca Bounds -/

private def b15Callees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) : CalleeEnv :=
  calleeEnvOfList pl bug15TryDecryptMachCFG.symSigs [
    tdDeallocPred!(m), tdSpqrRecvPred!(pl, m, F, K, pops), tdSameAccountPred!(m),
    fun s => ∃ sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr
        idx rc mk0 tail pa sa,
      s = abiCallSpecSret 7 0 (bug15ConsumeMkHitSpec m.Heap m.Block
        sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA rs ek ck ctr mt addr
        idx rc mk0 tail pa sa (bug15ConsumeMkStackNeed m.mallocStackNeed)),
    tdFindCkPred!(m, pops), tdLocalIkPred!(m, pops), tdRemoteIkPred!(m, pops),
    tdClearUnackPred!(m), tdTrFromPred!(m, pops), tdTrApplyPred!(m, pops),
    tdVerifyMacPred!(m, F, pops), tdMkgGenPred!(m, F, pops), tdAesDecPred!(pl, m, pops),
    tdAddrFmtPred!(pl, m, pops), tdMemcpyPred!
  ]

private theorem b15_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) (hrtPl : RuntimePlacement pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_cmk : pl.symAddr
      "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" =
      pl.atomAddr bug15ConsumeMkAtom.id)
    (hcode_cmk : ctx ⊢ CodeAtomLoaded bug15ConsumeMkAtom pl)
    (hcode_mkcl : ctx ⊢ CodeAtomLoaded bug15MkCloneAtom pl)
    (hcode_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hno_ven_td : ∀ off, pl.veneerAt bug15TryDecryptAtom.id off = none)
    (hno_ven_cmk : ∀ off, pl.veneerAt bug15ConsumeMkAtom.id off = none)
    (hno_ven_mkcl : ∀ off, pl.veneerAt bug15MkCloneAtom.id off = none)
    (hfind_idx : ∀ bufPtr theirEkPtr dqEk rcs theirEk,
      AbiCallOk onExit (pl.atomAddr bug15FindRecvChainIdxAtomId) ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr .full dqEk rcs theirEk))
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops)
    (hmlkem : pops.allowMlKem := by trivial) :
    VDec.Lift.CalleeAbiEnv onExit bug15TryDecryptAtom pl ctx (tdMcsBase m pops)
      bug15TryDecryptMachCFG.symSigs (b15Callees m F K pops)
      bug15TryDecryptMachCFG.sretSyms := by
  have hmcs : tdMcsBase m pops ≤ tdMcsBase m pops := Nat.le_refl _
  refine callee_abi_env [
    tdEntry_dealloc hno_ven_td hmcs hrtPl hrt hm,
    tdEntry_spqrRecv hno_ven_td hmcs pext hmlkem,
    tdEntry_sameAccount hno_ven_td hmcs pext,
    calleeEntryOk_abi_sret rfl (fun r _ _ _ => hno_ven_td r.offset)
      (fun _ ⟨sretPtr, rsPtr, ekPtr, ckPtr, addrPtr, dqEk, dqCk, dqA,
          rs, ek, ck, ctr, mt, addr, idx, rc, mk0, tail, pa, sa, hs⟩ =>
        ⟨_, hs, {}, by
            dsimp [bug15ConsumeMkHitSpec, bug15ConsumeMkStackNeed, bug15MkCloneStackNeed, tdMcsBase]
            simp only [Nat.max_def]; split <;> split <;> omega,
          by
            rw [hsym_cmk]
            exact bug15_consume_mk_hit_ok m sretPtr rsPtr ekPtr ckPtr addrPtr dqEk dqCk dqA
              rs ek ck ctr mt addr idx rc mk0 tail pa sa hrtPl hsym_mc
              hno_ven_cmk hno_ven_mkcl hcode_cmk hcode_mkcl hcode_mc hrt hm
              (fun bufPtr rcs => hfind_idx bufPtr ekPtr dqEk rcs ek)⟩),
    tdEntry_findCk hno_ven_td hmcs pext, tdEntry_localIk hno_ven_td hmcs pext,
    tdEntry_remoteIk hno_ven_td hmcs pext, tdEntry_clearUnack hno_ven_td hmcs pext,
    tdEntry_trFrom hno_ven_td hmcs pext, tdEntry_trApply hno_ven_td hmcs pext,
    tdEntry_verifyMac hno_ven_td hmcs pext, tdEntry_mkgGen hno_ven_td hmcs pext,
    tdEntry_aesDec hno_ven_td hmcs pext, tdEntry_addrFmt hno_ven_td hmcs hfmt_ok,
    tdEntry_memcpy hno_ven_td hcode_mc hsym_mc
  ]

private theorem ab0_off_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok bug15TryDecryptIR.allocas
      bug15TryDecryptHints.layout.allocaOffs ab)
    {off len : Nat} (hle : off + len ≤ 1408) :
    (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 :=
  td_ab0_off_bound hab rfl hle

private theorem ab0_off_ne_zero {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok bug15TryDecryptIR.allocas
      bug15TryDecryptHints.layout.allocaOffs ab)
    {off : Nat} (hle : off < 1408) : ab 0 + BitVec.ofNat 64 off ≠ 0#64 :=
  td_ab0_off_ne_zero hab rfl hle

private theorem ab0_align8 {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok bug15TryDecryptIR.allocas
      bug15TryDecryptHints.layout.allocaOffs ab)
    {off : Nat} (hmod : off % 8 = 0) (hle : off < 1408) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 :=
  td_ab0_align8 hab rfl rfl (by omega) (by omega)

section StageHelpers

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
  (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp)

/-! ## 2. Stage 1: `is_self_send` (Blocks 0, 1, 3, 4 -> 5) -/

private theorem b15_blk0_to_5_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug15TryDecryptIR.allocas
      bug15TryDecryptHints.layout.allocaOffs ab)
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
      IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 5
        [.i64 statePtr, .i64 selfW, .i64 (BitVec.zeroExtend 64 (msgTypeV.truncate 32)),
         .i64 smPtr, .i64 (BitVec.zeroExtend 64 (sessType.truncate 32)),
         .i64 receiverPtr, .i64 sretPtr]
        (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
          ptsToU64 (ab 0 + 48#64) .full senderPtr ∗ ptsToUninit (ab 0 + 56#64) 1352 ∗
          SessionStructureOwn m.Block statePtr .full sd ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ Keep)) :
    IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 0
      [.i64 sretPtr, .i64 statePtr, .i64 senderPtr, .i64 receiverPtr,
       .i64 smPtr, .i64 msgTypeV, .i64 sessType]
      (ptsToUninit (ab 0) 1408 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ Keep) := by
  ir_enter
  ir_alloca_split (ab 0), [8, 40, 8, 344, 56, 952]
  ir_steps
  ir_call (sessionStateLocalIkSpec m.Block (ab 0 + 400#64) statePtr .full sd pops.callStack)
  · rw [hlik_ok]; dsimp only [LocalIkResultOwn, IdentityKeyAt, PublicKeyAt]
    ir_exists pad23; ir_pure_left ⟨_, h23⟩; ir_pure_left _
    ir_steps; ir_branch_bv heq
    · exfalso; revert heq; decide
    · ir_enter
      let lb := localIk.publicKey.bytes.toList
      have hlb32 : lb.length = 32 := localIk.publicKey.bytes.toList_length
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        split_ik32_4_3_8_8_8_1 (ab 0 + 401#64) lb hlb32]
      ir_alloca_split (ab 0 + 456#64), [648, 8, 1, 167, 4, 3, 8, 8, 8, 1, 96]
      ir_steps
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        reassoc_ik32_4_3 (ab 0 + 401#64) lb hlb32]
      ir_steps
      rw [leBytes32_word32_exact (by simp [hlb32]),
          show (lb.take 4).take 3 = lb.take 3 by simp [List.take_take]]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, trunc8_zext32]
      ir_alloca_reclaim (ab 0 + 400#64), 56, [1, 3, 4, 8, 8, 8, 1, 23]
      ir_alloca_reclaim (ab 0 + 456#64), 824, [648, 8, 1, 167]
      ir_call (sessionStateRemoteIkSpec m.Block (ab 0 + 400#64) statePtr .full sd pops.callStack)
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
            split_ik32_4_2_8_8_1_8_1 (ab 0 + 402#64) rb hrb32]
          ir_alloca_split (ab 0 + 56#64), [296, 8, 1, 39]
          ir_alloca_split (ab 0 + 456#64), [520, 4, 2, 298]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_steps; ir_branch_bv hbit
          · exfalso; revert hbit; decide
          · ir_enter
            ir_alloca_reclaim (ab 0 + 400#64), 56, [1, 1, 4, 2, 8, 8, 1, 8, 1, 22]
            ir_alloca_split (ab 0 + 400#64), [8, 1, 47]
            ir_alloca_split (ab 0 + 56#64), [4, 2, 1, 8, 8, 8, 1, 264]
            ir_steps
            ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
              (reassoc_ik32_8_1 (ab 0 + 400#64) ((rb.drop 6).take 8) ((rb.drop 14).take 8)
                (by simp [hrb32]) (by simp [hrb32]))]
            ir_steps
            simp only [BitVec.add_assoc, trunc8_zext32, trunc16_zext32]
            ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
              (pack_ik32_3_4_8_8_8_1 (ab 0 + 1280#64) localIk
                (ab0_off_bound hab (off := 1280) (len := 32) (by omega)))]
            ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
              (pack_ik32_4_2_1_8_8_8_1 (ab 0 + 56#64) remoteIk
                (ab0_off_bound hab (off := 56) (len := 32) (by omega)))]
            ir_call (identityKeyIsSameAccountSpec m.Block (ab 0 + 1280#64) receiverPtr
                (ab 0 + 56#64) senderPtr .full dqR .full dqS
                localIk recipientName recipientDev32 remoteIk senderName senderDev32) with resW
            · ir_pure_left hresW; ir_steps
              dsimp only [IdentityKeyAt, PublicKeyAt]; ir_pure_left _; ir_pure_left _
              have _ := localIk.publicKey.bytes.toList_length
              have _ := remoteIk.publicKey.bytes.toList_length
              ir_alloca_reclaim (ab 0 + 56#64), 344, [32, 264, 8, 1, 39]
              ir_alloca_reclaim (ab 0 + 400#64), 56, [1, 8, 47]
              ir_alloca_reclaim (ab 0 + 456#64), 952, [520, 4, 2, 298, 32, 96]
              ir_alloca_reclaim (ab 0 + 56#64), 1352, [344, 56, 952]
              exact IRReaches.conseq (by sep_perm)
                (hk5 (BitVec.zeroExtend 64 (resW.truncate 32))
                  (zext64_trunc32_bne0_of_eq resW _ hresW))
            · exact ⟨rfl, rfl, rfl, rfl⟩
        · exfalso; revert hne; decide
      · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 400) (len := 56) (by omega), hrik_len⟩
  · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 400) (len := 56) (by omega), hlik_len⟩

/-! ## 3. Stage 2: `from_session_state` + `find_receiver_chain_key` (Blocks 5, 6, 10, 11 -> 12) -/

private theorem b15_blk5_to_12_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug15TryDecryptIR.allocas
      bug15TryDecryptHints.layout.allocaOffs ab)
    (statePtr selfW msgType32 smPtr sessType32 receiverPtr sretPtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (sd : ProtoSessionData) (selfS : Bool)
    (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (pa sa : Nat)
    (hself : (selfW.truncate 32 != 0#32) = selfS)
    (htr : pops.trExtract sd selfS = .ok tr)
    (hfind : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some (some ck))
    (hrc_ex : (∃ tr', pops.trExtract sd selfS = .ok tr') →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    (hk12 : ∀ pa1 sa1, pa - pops.callPhys ≤ pa1 → sa - pops.callSlots ≤ sa1 →
      IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 12
        [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)),
         .i64 smPtr, .i64 sretPtr, .i64 statePtr]
        (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗
          ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗
          ptsToU32 (ab 0 + 40#64) .full sm.counter ∗
          ptsToU32 (ab 0 + 44#64) .full (msgType32.truncate 32) ∗
          ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
          TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr ∗
          ptsToUninit (ab 0 + 320#64) 368 ∗
          ptsTo (ab 0 + 688#64) .full ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index) ∗
          ptsTo (ab 0 + 704#64) .full ((keyToBytes32 ck.key).take 16) ∗
          ptsToUninit (ab 0 + 720#64) 688 ∗
          SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
          SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗ m.Heap pa1 sa1 ∗ Keep)) :
    IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 5
      [.i64 statePtr, .i64 selfW, .i64 msgType32, .i64 smPtr, .i64 sessType32,
       .i64 receiverPtr, .i64 sretPtr]
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
        ptsToU64 (ab 0 + 48#64) .full senderPtr ∗ ptsToUninit (ab 0 + 56#64) 1352 ∗
        SessionStructureOwn m.Block statePtr .full sd ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗ m.Heap pa sa ∗ Keep) := by
  ir_enter
  ir_alloca_split (ab 0 + 56#64), [344, 264, 616, 32, 16, 80]
  ir_call (trFromSessionStateSpec m.Heap m.Block pops.trExtract pops.trSessionAfter
      (ab 0 + 400#64) statePtr sd selfS pa sa pops.callPhys pops.callSlots pops.callStack)
  · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
    rw [htr]; dsimp only [TripleRatchetResultOwn]
    ir_open_inv (reloc_tripleRatchet_word0 m.Block tr (ab 0 + 400#64) (ab 0 + 56#64)
        (ab0_off_bound hab (off := 56) (len := 264) (by omega))) as ⟨w0, tr256, hw0_ne, htr256⟩
    ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      split_ptsTo_256_16x16 (ab 0 + 408#64) tr256 htr256]
    ir_steps; ir_branch_bv heq
    · exact False.elim (vecNoneNiche_elim hw0_ne heq)
    · ir_enter
      ir_alloca_split (ab 0 + 8#64), [24, 8, 4, 4]
      ir_alloca_split (ab 0 + 56#64), [8, 32, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16, 16, 80]
      ir_alloca_split (ab 0 + 664#64), [8, 8, 4, 1, 3, 592]
      dsimp only [SmUnpacked]; ir_steps
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      repeat rw [leBytes128_word128_exact (by simp [htr256])]
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        (split_ptsTo_256_16x16 (ab 0 + 64#64) tr256 htr256).symm]
      ir_sep_rw [sepImp_mp (ptsToU64 (ab 0 + 56#64) .full w0 ∗ ptsTo (ab 0 + 64#64) .full tr256)
        (TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr)]
      ir_alloca_reclaim (ab 0 + 400#64), 40, [8, 16, 16]
      ir_alloca_reclaim (ab 0 + 440#64), 128, [16, 16, 16, 16, 16, 16, 16, 16]
      ir_alloca_reclaim (ab 0 + 568#64), 120, [16, 16, 16, 16, 16, 16, 8, 8, 4, 1, 3]
      ir_alloca_reclaim (ab 0 + 688#64), 720, [592, 16, 16, 16, 80]
      ir_alloca_reclaim (ab 0 + 440#64), 968, [128, 120, 720]
      dsimp only [TripleRatchetOwn]; ir_pure_left hb264
      ir_call (ratchetFindRecvChainKeySpec m.Block (ab 0 + 400#64) (ab 0 + 56#64) (smPtr + 56#64)
          .full dqSm tr.ratchet sm.senderRatchetKey pops.callStack)
      · ir_sep_rw [pack_tripleRatchet_parts m.Block (ab 0 + 56#64) tr tr.ratchet tr.pqrState hb264]
        rw [hfind]; dsimp only [FindRecvChainKeyResultOwn, ChainKeyAt]
        ir_pure_left _; ir_pure_left _; ir_steps; ir_branch_bv hne
        · ir_enter
          have hck32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
          ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
            split_ck36_4_8_4_4_16 (ab 0 + 404#64) ck]
          ir_alloca_split (ab 0 + 440#64), [248, 16, 4, 8, 4, 176, 16, 496]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_steps; ir_branch_bv hne1
          · exfalso; revert hne1; decide
          · ir_enter; ir_steps; simp only [zext64_trunc32]
            repeat rw [leBytes128_word128_exact (by simp [hck32, leBytes32])]
            ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
              join_bytes16_4_8_4 (ab 0 + 704#64) (keyToBytes32 ck.key) hck32]
            ir_alloca_reclaim (ab 0 + 320#64), 368, [80, 4, 4, 8, 4, 4, 16, 248]
            ir_alloca_reclaim (ab 0 + 720#64), 688, [176, 16, 496]
            exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm) (hk12 pa1 sa1 hpa1 hsa1)
        · exfalso; revert hne; decide
      · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 400) (len := 40) (by omega)⟩
  · exact ⟨rfl, rfl, hself, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 400) (len := 264) (by omega), hpa, hsa⟩

/-! ## 4. Stage 3: `fmt` + `Bug15ConsumeMk` + `spqr::recv` (Blocks 12, 13, 18, 19, 20 -> 21) -/

private theorem b15_blk18_to_21_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug15TryDecryptIR.allocas
      bug15TryDecryptHints.layout.allocaOffs ab)
    (fmtPtr smPtr sretPtr statePtr : BitVec 64) (dqSm : Dfrac)
    (ckIdx : BitVec 32) (pqrState : List (BitVec 8)) (sm : SignalMessage)
    (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (mk0 : MessageKeyGenerator) (pad4 tail52 fmtBytes : List (BitVec 8))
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
    (hk21 : ∀ (ms : MkgSplit mk0 (ab 0 + 400#64)) (spqrCap pa3 sa3 : Nat) (spqrPtr : BitVec 64),
      spqrOut.state.length ≤ spqrCap → spqrCap < 2 ^ 63 → spqrPtr ≠ 0#64 →
      (spqrCap ≠ 0 → spqrPtr.toNat + spqrCap ≤ 2 ^ 64) →
      pa2 - pops.spqrRecvPhys ≤ pa3 → sa2 - pops.spqrRecvSlots ≤ sa3 →
      IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 21
        [.i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.zeroExtend 64 1#32),
         .i64 (BitVec.zeroExtend 64 (word32OfBytesLE ms.pad4 0)),
         .i64 smPtr, .i64 sretPtr, .i64 statePtr]
        (ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full ckIdx ∗
          ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToU64 (ab 0 + 16#64) .full ms.ptr ∗
          ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 ms.cap) ∗
          RustVecU8Own m.Block (ab 0 + 232#64) .full pqrState ∗
          ptsToUninit (ab 0 + 400#64) 88 ∗ ptsToUninit (ab 0 + 976#64) 128 ∗
          ptsTo (ab 0 + 1104#64) .full ms.q0 ∗ ptsTo (ab 0 + 1120#64) .full ms.q1 ∗
          ptsTo (ab 0 + 1136#64) .full ms.q2 ∗ ptsTo (ab 0 + 1152#64) .full ms.q3 ∗
          ptsToUninit (ab 0 + 1168#64) 112 ∗
          ptsToU64 (ab 0 + 1280#64) .full (BitVec.ofNat 64 spqrCap) ∗
          ptsToU64 (ab 0 + 1288#64) .full spqrPtr ∗
          ptsToU64 (ab 0 + 1296#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
          OptVecU8Own m.Block (ab 0 + 1304#64) .full spqrOut.key ∗
          ptsToUninit (ab 0 + 1328#64) 80 ∗
          (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
            ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
            m.Block spqrPtr spqrCap) ∗
          (if ms.cap = 0 then emp else ptsTo ms.ptr .full mk0.seed ∗
            ptsToUninit (ms.ptr + BitVec.ofNat 64 mk0.seed.length) (ms.cap - mk0.seed.length) ∗
            m.Block ms.ptr ms.cap) ∗
          SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
          AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗ m.Heap pa3 sa3 ∗ Keep)) :
    IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 18
      [.i64 (BitVec.zeroExtend 64 ckIdx), .i64 (BitVec.ofNat 64 fmtCap), .i64 smPtr,
       .i64 fmtPtr, .i64 (BitVec.zeroExtend 64 1#32), .i64 sretPtr, .i64 statePtr]
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗
        RustVecU8Own m.Block (ab 0 + 232#64) .full pqrState ∗
        ptsToU32 (ab 0 + 400#64) .full 1#32 ∗ ptsTo (ab 0 + 404#64) .full pad4 ∗
        RustVecU8Own m.Block (ab 0 + 408#64) .full mk0.seed ∗
        ptsToU32 (ab 0 + 432#64) .full mk0.counter ∗ ptsTo (ab 0 + 436#64) .full tail52 ∗
        ptsToU64 (ab 0 + 976#64) .full (BitVec.ofNat 64 fmtCap) ∗
        ptsToU64 (ab 0 + 984#64) .full fmtPtr ∗
        ptsToU64 (ab 0 + 992#64) .full (BitVec.ofNat 64 fmtBytes.length) ∗
        ptsTo fmtPtr .full fmtBytes ∗
        (if fmtCap = 0 then emp else
          ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗
          m.Block fmtPtr fmtCap) ∗
        ptsToUninit (ab 0 + 1000#64) 408 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗ Keep) := by
  ir_enter
  ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
      RustVecU8Own m.Block (ab 0 + 408#64) .full mk0.seed ⊢ _)
    as ⟨mkgCap, mkgPtr, _, hmkg_le, hmkg_63, hmkg_nz, hmkg_bnd⟩
  let q0 := leBytes64 (BitVec.ofNat 64 mk0.seed.length) ++ leBytes32 mk0.counter ++ tail52.take 4
  let q1 := (tail52.drop 4).take 16
  let q2 := (tail52.drop 20).take 16
  let q3 := tail52.drop 36
  have hq0 : q0.length = 16 := by simp [q0, leBytes64, leBytes32, ht52]
  have hq1 : q1.length = 16 := by simp [q1, ht52]
  have hq2 : q2.length = 16 := by simp [q2, ht52]
  have hq3 : q3.length = 16 := by simp [q3, ht52]
  have hsp_mkg64 : (ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 mk0.seed.length) ∗
      ptsToU32 (ab 0 + 432#64) .full mk0.counter ∗ ptsTo (ab 0 + 436#64) .full tail52) =
      (ptsTo (ab 0 + 424#64) .full q0 ∗ ptsTo (ab 0 + 440#64) .full q1 ∗
       ptsTo (ab 0 + 456#64) .full q2 ∗ ptsTo (ab 0 + 472#64) .full q3) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      split_mkg_tail64 (ab 0 + 424#64) mk0.seed.length mk0.counter tail52 ht52
  have hp4_eq : ptsTo (ab 0 + 404#64) .full pad4 =
      ptsToU32 (ab 0 + 404#64) .full (word32OfBytesLE pad4 0) := ptsTo_eq_u32_of_len4 hp4
  let ms : MkgSplit mk0 (ab 0 + 400#64) :=
    ⟨mkgCap, mkgPtr, pad4, tail52, q0, q1, q2, q3, hp4, ht52, hmkg_le, hmkg_63, hmkg_nz,
      fun _ => hmkg_bnd, hq0, hq1, hq2, hq3,
      by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hp4_eq,
      by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hsp_mkg64⟩
  ir_sep_rw [hsp_mkg64]
  ir_sep_rw [hp4_eq]
  ir_alloca_reclaim (ab 0), 8, [8]
  ir_alloca_split (ab 0), [4, 4]
  ir_alloca_split (ab 0 + 8#64), [8, 16]
  ir_alloca_split (ab 0 + 1000#64), [104, 32, 32, 112, 32, 16, 80]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd, zext64_trunc32]
  rw [leBytes128_word128_exact hq0, leBytes128_word128_exact hq1,
      leBytes128_word128_exact hq2, leBytes128_word128_exact hq3]
  have hgo20 : IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 20
      [.i64 smPtr, .i64 (BitVec.zeroExtend 64 1#32),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)), .i64 sretPtr, .i64 statePtr]
      (ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full ckIdx ∗
        ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToU64 (ab 0 + 16#64) .full mkgPtr ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 mkgCap) ∗
        RustVecU8Own m.Block (ab 0 + 232#64) .full pqrState ∗
        ptsToU32 (ab 0 + 400#64) .full 1#32 ∗
        ptsToU32 (ab 0 + 404#64) .full (word32OfBytesLE pad4 0) ∗
        ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 mkgCap) ∗
        ptsToU64 (ab 0 + 416#64) .full mkgPtr ∗
        ptsTo (ab 0 + 424#64) .full q0 ∗ ptsTo (ab 0 + 440#64) .full q1 ∗
        ptsTo (ab 0 + 456#64) .full q2 ∗ ptsTo (ab 0 + 472#64) .full q3 ∗
        ptsToUninit (ab 0 + 976#64) 128 ∗
        ptsTo (ab 0 + 1104#64) .full q0 ∗ ptsTo (ab 0 + 1120#64) .full q1 ∗
        ptsTo (ab 0 + 1136#64) .full q2 ∗ ptsTo (ab 0 + 1152#64) .full q3 ∗
        ptsToUninit (ab 0 + 1168#64) 112 ∗
        ptsTo (ab 0 + 1280#64) .full q0 ∗ ptsTo (ab 0 + 1296#64) .full q1 ∗
        ptsToUninit (ab 0 + 1312#64) 16 ∗ ptsToUninit (ab 0 + 1328#64) 80 ∗
        (if mkgCap = 0 then emp else ptsTo mkgPtr .full mk0.seed ∗
          ptsToUninit (mkgPtr + BitVec.ofNat 64 mk0.seed.length) (mkgCap - mk0.seed.length) ∗
          m.Block mkgPtr mkgCap) ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗ Keep) := by
    ir_enter
    ir_sep_rw [reclaim_ptsTo (p := ab 0 + 424#64) hq0]
    ir_sep_rw [reclaim_ptsTo (p := ab 0 + 440#64) hq1]
    ir_sep_rw [reclaim_ptsTo (p := ab 0 + 456#64) hq2]
    ir_sep_rw [reclaim_ptsTo (p := ab 0 + 472#64) hq3]
    ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1280#64) hq0]
    ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1296#64) hq1]
    ir_alloca_reclaim (ab 0 + 400#64), 88, [4, 4, 8, 8, 16, 16, 16, 16]
    ir_alloca_reclaim (ab 0 + 1280#64), 48, [16, 16, 16]
    dsimp only [CliHwStorageInv, SmUnpacked]
    ir_call (spqrRecvSpec F K pops.trPqrValid pops.spqrRecvTerminates m.Heap m.Block
        (ab 0 + 232#64) smPtr (ab 0 + 1280#64) .full dqSm pqrState sm.pqRatchet
        (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa2 sa2
        pops.spqrRecvPhys pops.spqrRecvSlots pops.callStack)
    · ir_exists pa3; ir_exists sa3; ir_pure_left ⟨hpa3, hsa3⟩
      rw [hspqr_ok]; dsimp only [SpqrRecvResultOwn]
      ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
          RustVecU8Own m.Block (ab 0 + 1280#64) .full spqrOut.state ⊢ _)
        as ⟨spqrCap, spqrPtr, _, hspqr_le, hspqr_63, hspqr_nz, hspqr_bnd⟩
      simp only [BitVec.add_assoc, ↓reduceIte]; ir_steps; ir_branch_bv hneg1
      · exact False.elim (add_one_eq_zero_elim hspqr_63 hneg1)
      · exact IRReaches.conseq (by dsimp only [SmUnpacked, ms]; sep_perm)
          (hk21 ms spqrCap pa3 sa3 spqrPtr hspqr_le hspqr_63 hspqr_nz (fun _ => hspqr_bnd) hpa3 hsa3)
    · exact ⟨rfl, rfl, rfl, ab0_off_ne_zero hab (off := 232) (by omega),
        ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 232) (len := 24) (by omega),
        hsm_nz, hsm_al, hsm24, ab0_off_ne_zero hab (off := 1280) (by omega),
        ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 1280) (len := 48) (by omega),
        hpqr_len, hpqr_val, hsm_pqr, by rw [hspqr_ok]; rfl, hspqr_term, hpa2, hsa2⟩
  ir_branch_bv hfmtz
  all_goals ir_alloca_reclaim (ab 0 + 976#64), 128, [8, 8, 8, 104]
  · have hc0 : fmtCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hfmtz)
    subst hc0
    rw [List.eq_nil_of_length_eq_zero (show fmtBytes.length = 0 by omega), ptsTo_nil]
    simp only [↓reduceIte, emp_sepConj]
    exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm) hgo20
  · have hcnz : fmtCap ≠ 0 := by intro h0; subst h0; simp at hfmtz
    simp only [hcnz, ↓reduceIte]
    ir_enter
    ir_sep_rw [reclaim_vec_backing hfmt_le hfmt_bnd]
    ir_call (freeBlockNoRefundSpec m.Heap m.Block fmtPtr fmtCap pa2 sa2 m.freeStackNeed)
    · ir_steps; exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm) hgo20

private theorem b15_blk12_to_21_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug15TryDecryptIR.allocas
      bug15TryDecryptHints.layout.allocaOffs ab)
    (hvt : pl.atomAddr bug15FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
      pl.atomAddr bug15FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (idx : Nat) (rc : ReceiverChain) (mk0 : MessageKeyGenerator) (mksTail : List MessageKeyGenerator)
    (spqrOut : Recv) (sd1 : ProtoSessionData) (sm : SignalMessage)
    (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (msgType : MessageType) (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) (pa sa : Nat)
    (hmt : msgType32.truncate 8 = messageTypeByte msgType)
    (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0) (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hsm_pqr : sm.pqRatchet.length ≤ 2097152)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hctr_lt : sm.counter < ck.index)
    (hidx : tr.ratchet.receiverChains.findIdx? (fun c => c.senderRatchetKey == sm.senderRatchetKey) = some idx)
    (hrc : tr.ratchet.receiverChains[idx]? = some rc)
    (hmks : rc.messageKeys = mk0 :: mksTail) (hmk_ctr : mk0.counter = sm.counter)
    (hseed_lo : 1 ≤ mk0.seed.length) (hseed_hi : mk0.seed.length ≤ MAX_MALLOC_REQ)
    (hspqr_term : pops.spqrRecvTerminates tr.pqrState sm.pqRatchet)
    (hspqr_ok : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut)
    (hpa : pops.callPhys + mallocPhysCost mk0.seed.length + pops.spqrRecvPhys ≤ pa)
    (hsa : pops.callSlots + mallocSlotsCost mk0.seed.length + pops.spqrRecvSlots ≤ sa)
    (hk21 : ∀ (ms : MkgSplit mk0 (ab 0 + 400#64)) (spqrCap pa3 sa3 : Nat) (spqrPtr : BitVec 64),
      spqrOut.state.length ≤ spqrCap → spqrCap < 2 ^ 63 → spqrPtr ≠ 0#64 →
      (spqrCap ≠ 0 → spqrPtr.toNat + spqrCap ≤ 2 ^ 64) →
      pa - (pops.callPhys + mallocPhysCost mk0.seed.length + pops.spqrRecvPhys) ≤ pa3 →
      sa - (pops.callSlots + mallocSlotsCost mk0.seed.length + pops.spqrRecvSlots) ≤ sa3 →
      IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 21
        [.i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.zeroExtend 64 1#32),
         .i64 (BitVec.zeroExtend 64 (word32OfBytesLE ms.pad4 0)), .i64 smPtr, .i64 sretPtr, .i64 statePtr]
        (ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full ck.index ∗
          ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToU64 (ab 0 + 16#64) .full ms.ptr ∗
          ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 ms.cap) ∗
          ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗ ptsToU32 (ab 0 + 40#64) .full sm.counter ∗
          ptsToU32 (ab 0 + 44#64) .full (msgType32.truncate 32) ∗
          ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
          RatchetStateOwn m.Block (ab 0 + 56#64) .full tr.ratchet ∗
          RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState ∗
          IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey ∗
          IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey ∗
          ptsToUninit (ab 0 + 320#64) 80 ∗ ptsToUninit (ab 0 + 400#64) 88 ∗
          ptsToUninit (ab 0 + 488#64) 232 ∗ ptsToUninit (ab 0 + 720#64) 36 ∗
          ptsToUninit (ab 0 + 756#64) 220 ∗ ptsToUninit (ab 0 + 976#64) 128 ∗
          ptsTo (ab 0 + 1104#64) .full ms.q0 ∗ ptsTo (ab 0 + 1120#64) .full ms.q1 ∗
          ptsTo (ab 0 + 1136#64) .full ms.q2 ∗ ptsTo (ab 0 + 1152#64) .full ms.q3 ∗
          ptsToUninit (ab 0 + 1168#64) 112 ∗
          ptsToU64 (ab 0 + 1280#64) .full (BitVec.ofNat 64 spqrCap) ∗
          ptsToU64 (ab 0 + 1288#64) .full spqrPtr ∗
          ptsToU64 (ab 0 + 1296#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
          OptVecU8Own m.Block (ab 0 + 1304#64) .full spqrOut.key ∗
          ptsToUninit (ab 0 + 1328#64) 80 ∗
          (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
            ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
            m.Block spqrPtr spqrCap) ∗
          (if ms.cap = 0 then emp else ptsTo ms.ptr .full mk0.seed ∗
            ptsToUninit (ms.ptr + BitVec.ofNat 64 mk0.seed.length) (ms.cap - mk0.seed.length) ∗
            m.Block ms.ptr ms.cap) ∗
          SessionStructureOwn m.Block statePtr .full sd1 ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
          SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
          AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗ m.Heap pa3 sa3 ∗ Keep)) :
    IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 12
      [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)),
       .i64 smPtr, .i64 sretPtr, .i64 statePtr]
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 24 ∗
        ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗ ptsToU32 (ab 0 + 40#64) .full sm.counter ∗
        ptsToU32 (ab 0 + 44#64) .full (msgType32.truncate 32) ∗
        ptsToU64 (ab 0 + 48#64) .full senderPtr ∗ TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr ∗
        ptsToUninit (ab 0 + 320#64) 368 ∗
        ptsTo (ab 0 + 688#64) .full ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index) ∗
        ptsTo (ab 0 + 704#64) .full ((keyToBytes32 ck.key).take 16) ∗
        ptsToUninit (ab 0 + 720#64) 688 ∗ SessionStructureOwn m.Block statePtr .full sd1 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗ CliHwStorageInv pl ∗ m.Heap pa sa ∗ Keep) := by
  have _hsym23 : (b15Callees m F K pops).symAddr 23 = pl.atomAddr bug15FmtVtableAtomId := BitVec.add_zero _
  have hckb32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  ir_enter
  ir_alloca_split (ab 0 + 720#64), [16, 4, 16, 220, 8, 8, 8, 24, 8, 8, 8, 360]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  rw [leBytes128_word128_exact (by simp [hckb32, leBytes32])]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using split_ck_d20_idx (ab 0 + 740#64) ck]
  simp only [BitVec.add_assoc, _hsym23, zext64_trunc32, word32OfBytesLE_ck_drop12]
  rw [leBytes128_word128_exact (by simp [hckb32]),
      show BitVec.zeroExtend 64 ((0x20#32 &&& 0xffff#32) ||| 0x60000000#32) = 0x60000020#64 from rfl,
      show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    pack_ck36_16_4_12_4 (ab 0 + 720#64) ck (ab0_off_bound hab (off := 720) (len := 36) (by omega))]
  ir_call (protocolAddressFmtSpec pl m.Heap m.Block senderPtr (ab 0 + 1024#64) (ab 0 + 976#64)
      (pl.atomAddr bug15FmtVtableAtomId) dqS senderName senderDev32 pa sa
      pops.callPhys pops.callSlots pops.callStack) with rfmt
  · ir_exists pa1; ir_exists sa1; ir_exists fmtBytes; ir_pure_left ⟨hfmt0, hpa1, hsa1⟩
    ir_steps; ir_branch_bv hnz_fmt
    · exfalso; exact absurd hfmt0 (by simpa using hnz_fmt)
    · ir_alloca_reclaim (ab 0 + 688#64), 32, [16, 16]
      ir_alloca_reclaim (ab 0 + 1000#64), 408, [24, 24, 360]
      ir_enter
      ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
          RustVecU8Own m.Block (ab 0 + 976#64) .full fmtBytes ⊢ _)
        as ⟨fmtCap, fmtPtr, _, hfmt_le, hfmt_63, hfmt_nz, hfmt_bnd⟩
      simp only [↓reduceIte]
      ir_sep_rw [vec_backing_split_ptsTo hfmt_le]
      ir_alloca_reclaim (ab 0 + 320#64), 400, [368, 32]
      ir_alloca_split (ab 0 + 320#64), [80, 88, 232]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_sep_rw [ptsToU32_pair_eq (ab 0 + 40#64) sm.counter (msgType32.truncate 32)]
      ir_steps
      ir_sep_rw [(ptsToU32_pair_eq (ab 0 + 40#64) sm.counter (msgType32.truncate 32)).symm]
      dsimp only [TripleRatchetOwn, SmUnpacked]; ir_pure_left _
      simp only [BitVec.add_assoc]
      ir_call (bug15ConsumeMkHitSpec m.Heap m.Block (ab 0 + 400#64) (ab 0 + 56#64)
          (smPtr + 0x38#64) (ab 0 + 720#64) fmtPtr dqSm .full .full tr.ratchet sm.senderRatchetKey
          ck sm.counter msgType fmtBytes idx rc mk0 mksTail pa1 sa1
          (bug15ConsumeMkStackNeed m.mallocStackNeed))
      · dsimp only [LibsignalBinary.Proofs.Protocol.DoubleRatchet1a.ConsumeMessageKeyResultOwn,
          LibsignalBinary.Proofs.Protocol.RatchetKeys1a.MessageKeyGenValOwn]
        ir_exists pad4; ir_exists tail52; ir_pure_left ⟨_, _, hp4, ht52⟩
        ir_steps; ir_branch_bv hne2
        · simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_sep_rw [reclaim_chainKeyAt (ab 0 + 720#64) ck]
          exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
            (b15_blk18_to_21_ok m F K pops ab post
              (ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗
                ptsToU32 (ab 0 + 40#64) .full sm.counter ∗
                ptsToU32 (ab 0 + 44#64) .full (msgType32.truncate 32) ∗
                ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
                RatchetStateOwn m.Block (ab 0 + 56#64) .full tr.ratchet ∗
                IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey ∗
                IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey ∗
                ptsToUninit (ab 0 + 320#64) 80 ∗ ptsToUninit (ab 0 + 488#64) 232 ∗
                ptsToUninit (ab 0 + 720#64) 36 ∗ ptsToUninit (ab 0 + 756#64) 220 ∗
                SessionStructureOwn m.Block statePtr .full sd1 ∗
                ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
                ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ Keep)
              hab fmtPtr smPtr sretPtr statePtr dqSm ck.index tr.pqrState sm smAddrs smPad
              mk0 pad4 tail52 fmtBytes spqrOut fmtCap
              (pa1 - mallocPhysCost mk0.seed.length) (sa1 - mallocSlotsCost mk0.seed.length)
              hsm_nz hsm_al (by omega) hsm_pqr hpqr_len hpqr_val hspqr_term hspqr_ok
              hp4 ht52 hfmt_le hfmt_63 hfmt_nz hfmt_bnd (by omega) (by omega)
              fun ms spqrCap pa3 sa3 spqrPtr hspqr_le hspqr_63 hspqr_nz hspqr_bnd hpa3 hsa3 =>
                IRReaches.conseq (by sep_perm)
                  (hk21 ms spqrCap pa3 sa3 spqrPtr hspqr_le hspqr_63 hspqr_nz hspqr_bnd
                    (by omega) (by omega)))
        · exfalso; revert hne2; decide
      · exact ⟨rfl, rfl, rfl, rfl, by bv_omega, by rw [zext64_trunc32_trunc8]; exact hmt,
          rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 400) (len := 88) (by omega), by omega, by omega,
          hctr_lt, hidx, hrc, hmks, hmk_ctr, hseed_lo, hseed_hi, by omega, by omega⟩
  · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 1024) (len := 24) (by omega),
      ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 976) (len := 24) (by omega),
      hvt, serviceIdParse_length_le_1048576 hsnd_sid, by omega, by omega⟩

/-! ## 5. Stage 4: `generate_keys` + `verify_mac` + `aes_decrypt` + Bug15 `is_skipped` + Epilogue -/

private theorem b15_blk15_ok (Keep : SepProp) (sretPtr statePtr : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (sd : ProtoSessionData) (pt : List (BitVec 8))
    (pa sa : Nat)
    (hab : AllocaBaseBoundsMod16Ok bug15TryDecryptIR.allocas
      bug15TryDecryptHints.layout.allocaOffs ab)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    (hret : (∃ₛ pa' sa' : Nat, ⌜pa - pops.callPhys ≤ pa' ∧ sa - pops.callSlots ≤ sa'⌝ ∗
        PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full
          { applyTrProto tr sd with pendingPreKey := none, pendingKyberPreKey := none } ∗
        m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1408 ∗ Keep) ⊢ post []) :
    IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 15
      [.i64 sretPtr, .i64 statePtr]
      (ptsToUninit sretPtr 48 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
        ptsToUninit (ab 0) 56 ∗ TripleRatchetOwn m.Block (ab 0 + 56#64) .full tr ∗
        ptsToUninit (ab 0 + 320#64) 40 ∗ RustVecU8Own m.Block (ab 0 + 360#64) .full pt ∗
        ptsToUninit (ab 0 + 384#64) 1024 ∗ m.Heap pa sa ∗ Keep) := by
  ir_enter
  ir_open_inv (reloc_vecU8 m.Block .full pt (ab 0 + 360#64) (sretPtr + 8#64) (by bv_omega))
    as [pt24, hpt24]
  ir_open_inv (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_tripleRatchet m.Block .full tr
    (ab 0 + 56#64) (ab 0 + 400#64) (ab0_off_bound hab (off := 400) (len := 264) (by omega)))
    as [tr264, htr264]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    split_vec24_16_8 (ab 0 + 360#64) pt24 hpt24]
  ir_alloca_split sretPtr, [8, 16, 8, 16]
  ir_alloca_split (ab 0 + 320#64), [16, 8, 16]
  ir_alloca_split (ab 0 + 384#64), [16, 264, 744]
  ir_steps
  rw [leBytes128_word128_exact (by simp [hpt24]),
      show ab 0 + 384#64 + 16#64 = ab 0 + 400#64 by bv_omega]
  ir_call (memcpyUninitSpec .full tr264) with _mc
  · ir_pure_left _
    ir_sep_rw [sepImp_mp (ptsTo (ab 0 + 400#64) .full tr264)
      (TripleRatchetOwn m.Block (ab 0 + 400#64) .full tr)]
    ir_steps
    ir_call (trApplyToSessionStateSpec m.Heap m.Block (ab 0 + 400#64) statePtr tr sd pa sa
        pops.callPhys pops.callSlots pops.callStack)
    · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
      ir_steps
      ir_call (clearUnackPreKeyMsgSpec m.Heap m.Block statePtr (applyTrProto tr sd) pa1 sa1
          m.freeStackNeed) with _cu
      ir_steps
      ir_materialize_uninit (sretPtr + 32#64), pad16, hpad16
      ir_alloca_reclaim (ab 0), 1408, [56, 264, 16, 8, 16, 16, 8, 16, 264, 744]
      ir_sep_rw [pack_pollReady_ok m.Block sretPtr pt pt24 pad16 hsret48 hpt24 hpad16]
      refine IRReaches.conseq (Entails.trans ?_ hret) (by ir_enter; ir_ret)
      refine Entails.trans ?_ (sepExists_intro _ pa1)
      refine Entails.trans ?_ (sepExists_intro _ sa1)
      exact pure_sepConj_intro_left ⟨hpa1, hsa1⟩ (by sep_perm)
    · exact ⟨rfl, rfl, hpa, hsa⟩
  · exact ⟨htr264, ab0_off_bound hab (off := 400) (len := 264) (by omega),
      ab0_off_bound hab (off := 56) (len := 264) (by omega)⟩

private theorem b15_blk21_to_9_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok bug15TryDecryptIR.allocas
      bug15TryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr spqrPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (smPad : List (BitVec 8))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (mk0 : MessageKeyGenerator) (ms : MkgSplit mk0 (ab 0 + 400#64))
    (spqrOut : Recv) (spqrCap : Nat) (salt : CryptoGames.HKDF.Salt) (pt : List (BitVec 8))
    (pa3 sa3 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsender_nz : senderPtr ≠ 0#64)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad : smPad.length = 7)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_addrs : smAddrs = sm.addresses) (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true)
    (hvm : pops.allowSignalMsgVerifyMac) (hctr_lt : sm.counter < ck.index)
    (hmkg_seed_lt : mk0.seed.length < 2 ^ 61)
    (hspqr_le : spqrOut.state.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrCap ≠ 0 → spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hmac_ok : pops.verifyMacEval F sm
      (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
      tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed mk0) salt).macKey = true)
    (haes_ok : aesCbcDecrypt aes256Dec
      (bytesToKey (keyToBytes32 (evalMkgGenerateKeys F (.seed mk0) salt).cipherKey))
      (bytesToBlock (blockToBytesLE (evalMkgGenerateKeys F (.seed mk0) salt).iv))
      sm.ciphertext = some pt)
    (hpa3 : 2 * pops.callPhys + mallocPhysCost sm.ciphertext.length ≤ pa3)
    (hsa3 : 2 * pops.callSlots + mallocSlotsCost sm.ciphertext.length ≤ sa3)
    (hret_ok : ∀ pa' sa',
      pa3 - (2 * pops.callPhys + mallocPhysCost sm.ciphertext.length) ≤ pa' →
      sa3 - (2 * pops.callSlots + mallocSlotsCost sm.ciphertext.length) ≤ sa' →
      (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full
          { applyTrProto tr sd1 with pendingPreKey := none, pendingKyberPreKey := none } ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1408 ∗ Keep) ⊢ post []) :
    IRReaches bug15TryDecryptIR (b15Callees m F K pops) ab post 21
      [.i64 (BitVec.ofNat 64 spqrCap), .i64 (BitVec.zeroExtend 64 1#32),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE ms.pad4 0)), .i64 smPtr, .i64 sretPtr, .i64 statePtr]
      (ptsToUninit (ab 0) 4 ∗ ptsToU32 (ab 0 + 4#64) .full ck.index ∗
        ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToU64 (ab 0 + 16#64) .full ms.ptr ∗
        ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 ms.cap) ∗
        ptsToU64 (ab 0 + 32#64) .full receiverPtr ∗ ptsToU32 (ab 0 + 40#64) .full sm.counter ∗
        ptsToU32 (ab 0 + 44#64) .full (msgType32.truncate 32) ∗
        ptsToU64 (ab 0 + 48#64) .full senderPtr ∗
        RatchetStateOwn m.Block (ab 0 + 56#64) .full tr.ratchet ∗
        RustVecU8Own m.Block (ab 0 + 232#64) .full tr.pqrState ∗
        IdentityKeyAt (ab 0 + 256#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (ab 0 + 288#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (ab 0 + 320#64) 80 ∗ ptsToUninit (ab 0 + 400#64) 88 ∗
        ptsToUninit (ab 0 + 488#64) 232 ∗ ptsToUninit (ab 0 + 720#64) 36 ∗
        ptsToUninit (ab 0 + 756#64) 220 ∗ ptsToUninit (ab 0 + 976#64) 128 ∗
        ptsTo (ab 0 + 1104#64) .full ms.q0 ∗ ptsTo (ab 0 + 1120#64) .full ms.q1 ∗
        ptsTo (ab 0 + 1136#64) .full ms.q2 ∗ ptsTo (ab 0 + 1152#64) .full ms.q3 ∗
        ptsToUninit (ab 0 + 1168#64) 112 ∗
        ptsToU64 (ab 0 + 1280#64) .full (BitVec.ofNat 64 spqrCap) ∗
        ptsToU64 (ab 0 + 1288#64) .full spqrPtr ∗
        ptsToU64 (ab 0 + 1296#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
        OptVecU8Own m.Block (ab 0 + 1304#64) .full spqrOut.key ∗
        ptsToUninit (ab 0 + 1328#64) 80 ∗
        (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrOut.state ∗
          ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrOut.state.length) (spqrCap - spqrOut.state.length) ∗
          m.Block spqrPtr spqrCap) ∗
        (if ms.cap = 0 then emp else ptsTo ms.ptr .full mk0.seed ∗
          ptsToUninit (ms.ptr + BitVec.ofNat 64 mk0.seed.length) (ms.cap - mk0.seed.length) ∗
          m.Block ms.ptr ms.cap) ∗
        SessionStructureOwn m.Block statePtr .full sd1 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗ m.Heap pa3 sa3 ∗
        ptsToUninit sretPtr 48 ∗ Keep) := by
  ir_enter
  ir_open_inv (reloc_optVecU8 m.Block spqrOut.key (ab 0 + 1304#64) (ab 0 + 864#64)
    (ab0_off_bound hab (off := 864) (len := 24) (by omega))) as ⟨pq24, hpq24⟩
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    split_vec24_16_8 (ab 0 + 1304#64) pq24 hpq24]
  ir_alloca_split (ab 0 + 400#64), [4, 4, 16, 16, 16, 16, 16]
  ir_alloca_split (ab 0 + 756#64), [108, 16, 8, 88]
  have _ := ms.hq0; have _ := ms.hq1; have _ := ms.hq2; have _ := ms.hq3
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd, zext64_trunc32]
  rw [leBytes128_word128_exact (xs := pq24.take 16) (by simp [hpq24]),
      leBytes128_word128_exact ms.hq0, leBytes128_word128_exact ms.hq1,
      leBytes128_word128_exact ms.hq2, leBytes128_word128_exact ms.hq3]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (split_vec24_16_8 (ab 0 + 864#64) pq24 hpq24).symm]
  ir_sep_rw [sepImp_mp (ptsTo (ab 0 + 864#64) .full pq24)
    (OptVecU8Own m.Block (ab 0 + 864#64) .full spqrOut.key)]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (pack_mkg_val_seed m.Block (ab 0 + 400#64) mk0 ms
      (ab0_align8 hab (by decide) (by omega)) (ab0_off_bound hab (off := 400) (len := 88) (by omega)))]
  ir_alloca_reclaim (ab 0 + 1280#64), 128, [8, 8, 8, 16, 8, 80]
  ir_alloca_split (ab 0 + 1280#64), [84, 44]
  ir_alloca_reclaim (ab 0 + 1104#64), 176, [16, 16, 16, 16, 112]
  ir_call (mkgGenerateKeysSpec F m.Heap m.Block (ab 0 + 400#64) (ab 0 + 864#64) (ab 0 + 1280#64)
      (.seed mk0) spqrOut.key salt pa3 sa3 pops.callStack)
  · ir_exists pa4; ir_exists sa4; ir_pure_left ⟨hpa4, hsa4⟩
    let mks := evalMkgGenerateKeys F (.seed mk0) salt
    dsimp only [MessageKeysAt]; ir_pure_left _
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_alloca_split (ab 0 + 400#64), [48, 40]
    ir_steps
    ir_sep_rw [smUnpacked_to_own m.Block smPtr dqSm sm smAddrs smPad hsm120 hsmPad]
    rcases td_addr_wit (block := m.Block) (senderPtr := senderPtr) (receiverPtr := receiverPtr)
      (dqS := dqS) (dqR := dqR) (sDev := senderDev32) (rDev := recipientDev32) (sm := sm)
      hsnd_sid hrcp_sid with ⟨hser_some, haddr_wit⟩
    ir_call (signalMessageVerifyMacSpec F m.Heap m.Block (ab 0 + 400#64) smPtr senderPtr
        receiverPtr (ab 0 + 288#64) (ab 0 + 256#64) (ab 0 + 1312#64) dqSm .full .full .full
        sm smAddrs
        (ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32)
        (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
        tr.remoteIdentityKey tr.localIdentityKey mks.macKey pa4 sa4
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
          ir_alloca_split (ab 0 + 976#64), [24, 104]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; ir_steps
          ir_call (aes256CbcDecryptSpec pl m.Heap m.Block (ab 0 + 976#64) ctPtr (ab 0 + 1280#64)
              (ab 0 + 1344#64) dqSm .full .full sm.ciphertext (keyToBytes32 mks.cipherKey)
              (blockToBytesLE mks.iv) MAX_MALLOC_REQ pa5 sa5
              m.mallocStackNeed m.freeStackNeed pops.callStack)
          · ir_exists pa6; ir_exists sa6; ir_pure_left ⟨hpa6, hsa6⟩
            ir_sep_rw [repack_sm_after_aes m.Block smPtr ctPtr dqSm sm smAddrs smP7 hsm120' hsmP7]
            ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
              reclaim_messageKeys_84_at (ab 0 + 1280#64) mks]
            ir_alloca_reclaim (ab 0 + 400#64), 576, [8, 1, 39, 40, 232, 36, 108, 24, 88]
            ir_alloca_reclaim (ab 0 + 1000#64), 408, [104, 176, 84, 44]
            dsimp only [AesCbcDecResultOwn]; rw [haes_ok]; dsimp only
            rw [AtomSep.sepExists_sepConj_left]; ir_exists outPtr; ir_pure_left ⟨hout_nz, hpt_lt⟩
            ir_steps; ir_branch_bv hneg1
            · exact False.elim (add_one_eq_zero_elim hct63 hneg1)
            · ir_enter
              ir_open_inv (aes_out_va_bound hpt_lt hct63) as hout_bnd
              ir_sep_rw [ptsToU64_pair_eq (ab 0 + 976#64) (BitVec.ofNat 64 sm.ciphertext.length) outPtr]
              ir_alloca_split (ab 0 + 400#64), [368, 16, 8, 184]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]; ir_steps
              have h128_out := leBytes128_word128_exact
                (by simp [leBytes64] :
                  (leBytes64 (BitVec.ofNat 64 sm.ciphertext.length) ++ leBytes64 outPtr).length = 16)
              rw [h128_out]; ir_branch_bv hls
              · exact absurd (decide_eq_true_eq.mp hls) (BitVec.not_le.mpr hctr_lt)
              · ir_enter
                ir_alloca_split (ab 0 + 320#64), [40, 16, 8, 16]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]; ir_steps
                rw [h128_out,
                    ← ptsToU64_pair_eq (ab 0 + 360#64) (BitVec.ofNat 64 sm.ciphertext.length) outPtr]
                let hgo15 := b15_blk15_ok m F K pops ab post
                  (ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
                    ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
                    SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
                    AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗ Keep)
                  sretPtr statePtr tr sd1 pt pa6 sa6 hab hsret48 (by omega) (by omega)
                  (sepExists_elim fun pa7 => sepExists_elim fun sa7 =>
                    pure_sepConj_elim_left fun ⟨hpa7, hsa7⟩ =>
                      Entails.trans (by dsimp only [CliHwStorageInv]; sep_perm)
                        (hret_ok pa7 sa7 (by omega) (by omega)))
                ir_branch_bv hspz
                all_goals
                  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                    (pack_tripleRatchet_parts m.Block (ab 0 + 56#64) tr tr.ratchet tr.pqrState
                      (ab0_off_bound hab (off := 56) (len := 264) (by omega)))]
                  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                    (pack_rustVecU8_nonempty m.Block (ab 0 + 360#64) outPtr pt sm.ciphertext.length
                      (ab0_off_bound hab (off := 360) (len := 24) (by omega))
                      hpt_lt hct63 hout_nz hout_bnd)]
                  ir_alloca_reclaim (ab 0 + 384#64), 1024, [16, 368, 16, 8, 184, 16, 8, 408]
                · have hc0 : spqrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hspz)
                  simp only [hc0, ↓reduceIte]
                  ir_alloca_reclaim (ab 0), 56, [4, 4, 8, 8, 8, 8, 4, 4, 8]
                  exact IRReaches.conseq (by sep_perm) hgo15
                · have hcnz : spqrCap ≠ 0 := by intro h0; subst h0; simp at hspz
                  simp only [hcnz, ↓reduceIte]; ir_enter
                  ir_sep_rw [reclaim_vec_backing hspqr_le (hspqr_bnd hcnz)]; ir_steps
                  ir_call (freeBlockNoRefundSpec m.Heap m.Block spqrPtr spqrCap pa6 sa6 m.freeStackNeed)
                  · ir_steps
                    ir_alloca_reclaim (ab 0), 56, [4, 4, 8, 8, 8, 8, 4, 4, 8]
                    exact IRReaches.conseq (by sep_perm) hgo15
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [keyToBytes32],
              by simp [blockToBytesLE], hct63, hsm_ct, hct_lt, by omega, by omega⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 400) (len := 48) (by omega),
        ab0_off_bound hab (off := 1312) (len := 32) (by omega),
        hsm_ser_lo, hsm_ser_hi, hsm_addrs,
        ⟨fun h0 => absurd h0 hsender_nz, fun hn => absurd hn hser_some⟩, by omega, by omega⟩
  · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 400) (len := 88) (by omega),
      ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 864) (len := 24) (by omega),
      ab0_off_bound hab (off := 1280) (len := 84) (by omega),
      hsalt, (fun _ h => nomatch h), (fun _ h => by injection h with hg; subst hg; exact hmkg_seed_lt)⟩

end StageHelpers

/-! ## 6. Headline `AbiCallOk` Theorem (`bug15_try_decrypt_hit_ok`) -/

private theorem b15_td_ir_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp)
    (hvt : pl.atomAddr bug15FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
      pl.atomAddr bug15FmtVtableAtomId =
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
    (hpred : pops.tryDecryptPred sd sm msgType
        senderName (senderDev32.truncate 8) recipientName (recipientDev32.truncate 8) tape →
      Bug15TryDecryptHitPre F K pops sd sm msgType
        senderName (senderDev32.truncate 8) recipientName (recipientDev32.truncate 8)) :
    VDec.IR.IRFnOkAllocaBoundsMod16 bug15TryDecryptHints.layout.allocaOffs
      bug15TryDecryptIR (b15Callees m F K pops)
      (abiCallSpec 7 0
        (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
          smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
          senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)) := by
  intro ab args hab
  rw [show allocasUninit ab bug15TryDecryptIR.allocas 0 = ptsToUninit (ab 0) 1408 by
        simp [bug15TryDecryptIR, allocasUninit, sepConj_emp]]
  cases hpk : VDec.Lift.packArgsAux {} 0 7 args with
  | none =>
    dsimp only [abiCallSpec, VDec.Lift.abiCallPre]; rw [hpk]; dsimp only [Option.elim]
    ir_pure_left hf; exact False.elim hf
  | some rb =>
    rcases packArgsAux_eq_some_7 args rb hpk with
      ⟨v0, v1, v2, v3, v4, v5, v6, rfl, rx0, rx1, rx2, rx3, rx4, rx5, rx6⟩
    dsimp only [abiCallSpec, VDec.Lift.abiCallPre]; rw [hpk]
    dsimp only [Option.elim, tryDecryptWithStateSpec]
    ir_pure_left ⟨h0, h1, h2, h3, h4, h5, h6, _, _, hsret48, _, _, hsend_nz, _, _, _,
      hsm_nz, hsm_al, hsm_addrs, hbd, hpred_in, hpa_tot, hsa_tot⟩
    rw [rx0] at h0; rw [rx1] at h1; rw [rx2] at h2; rw [rx3] at h3
    rw [rx4] at h4; rw [rx5] at h5; rw [rx6] at h6
    clear rx0 rx1 rx2 rx3 rx4 rx5 rx6
    subst v0; subst v1; subst v2; subst v3; subst v4; subst v6
    rcases hbd with
      ⟨hlik_len, hrik_len, _, hsnd_sid, hrcp_sid, hsm_ser_lo, hsm_ser_hi, hsm_pqr, hsm_ct, htr_all⟩
    rcases hpred hpred_in with ⟨localIk, remoteIk, tr, ck, idx, rc, mk0, mksTail, spqrOut, salt, pt,
      hlik_ok, hrem_ne, hrik_ok, htr_ok, hfind_ok, hctr_lt, hidx, hrc_at, hmks, hmk_ctr,
      hseed_lo, hseed_hi, hcmk_phys, hcmk_slots, hcmk_eval, hspqr_term, hspqr_ok, hsalt, hspqr_st,
      hmac_8, haes_ok⟩
    have hmac_ok : pops.verifyMacEval F sm
        (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
        tr.remoteIdentityKey tr.localIdentityKey
        (evalMkgGenerateKeys F (.seed mk0) salt).macKey = true := by
      rw [serAddrs_trunc8_eq]; exact hmac_8
    have heval : evalTryDecryptWithStateGen F K pops sd sm msgType
        senderName senderDev32 recipientName recipientDev32 tape =
        .ok (pt, { applyTrProto tr sd with pendingPreKey := none, pendingKyberPreKey := none },
          tr.remoteIdentityKey) := by
      have hself : evalIsSelfSend sd recipientName senderName =
          isSameAccountBool localIk recipientName remoteIk senderName := by
        unfold evalIsSelfSend; rw [hlik_ok, hrem_ne]; simp [hrik_ok]
      unfold evalTryDecryptWithStateGen
      rw [hself]; dsimp only; rw [htr_ok]; dsimp only; rw [hfind_ok]; dsimp only
      simp only [hcmk_eval, hspqr_ok, hsalt, hmac_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        haes_ok, hspqr_st, ite_self]
    have hpan : (evalTryDecryptWithStateGen F K pops sd sm msgType
        senderName senderDev32 recipientName recipientDev32 tape).isPanic = false := by
      rw [heval]; rfl
    rw [hpan]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
    ir_open_inv (by unfold SignalMessageOwn; exact Entails.rfl :
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _) as ⟨smPad, hsm120, hsmPad⟩
    rcases htr_all _ tr htr_ok with
      ⟨hrc_map, _, _, _, hpqr_len, hpqr_val, _, hseed_lt, _, _, hvm, _, _, _, _⟩
    have hmk0_lt : mk0.seed.length < 2 ^ 61 :=
      hseed_lt rc (List.mem_of_getElem? hrc_at) mk0 (by rw [hmks]; exact List.mem_cons_self)
    have hmt_zext : (BitVec.zeroExtend 64 (v5.truncate 32)).truncate 8 = messageTypeByte msgType := by
      rw [zext64_trunc32_trunc8]; exact h5
    let tailP : List VDec.IR.Val → SepProp := fun retVals =>
      abiCallPost
        (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
          smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
          senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)
        [.i64 sretPtr, .i64 statePtr, .i64 senderPtr, .i64 receiverPtr, .i64 smPtr,
         .i64 v5, .i64 sessType] 0 retVals ∗
      ptsToUninit (ab 0) 1408
    refine IRReaches.change_tailPost_of_noTailCall (tailPost1 := tailP) (by decide) ?_
    refine IRReaches.conseq (by sep_perm)
      (b15_blk0_to_5_ok m F K pops ab tailP _ hab sretPtr statePtr senderPtr receiverPtr smPtr v5
        sessType dqS dqR sd localIk remoteIk senderName senderDev32 recipientName recipientDev32
        hlik_len hrik_len hlik_ok hrem_ne hrik_ok fun selfW hself => ?_)
    refine IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
      (b15_blk5_to_12_ok m F K pops ab tailP _ hab statePtr selfW
        (BitVec.zeroExtend 64 (v5.truncate 32)) smPtr (BitVec.zeroExtend 64 (sessType.truncate 32))
        receiverPtr sretPtr senderPtr dqSm sd
        (isSameAccountBool localIk recipientName remoteIk senderName) tr ck sm smAddrs smPad
        physAvail slotsAvail hself htr_ok hfind_ok (fun _ => hrc_map)
        (by clear * - hpa_tot; unfold tryDecryptPhysCost at hpa_tot; omega)
        (by clear * - hsa_tot; unfold tryDecryptSlotsCost at hsa_tot; omega)
        fun pa1 sa1 hpa1 hsa1 => ?_)
    refine IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
      (b15_blk12_to_21_ok m F K pops ab tailP _ hab hvt
        (BitVec.zeroExtend 64 (v5.truncate 32)) smPtr sretPtr statePtr receiverPtr senderPtr
        dqS dqR dqSm tr ck idx rc mk0 mksTail spqrOut (pops.trSessionAfter sd) sm smAddrs smPad
        msgType senderName senderDev32 recipientName recipientDev32 pa1 sa1
        hmt_zext hsm_nz hsm_al hsm120 hsnd_sid hsm_pqr hpqr_len hpqr_val hctr_lt hidx hrc_at
        hmks hmk_ctr hseed_lo hseed_hi hspqr_term hspqr_ok
        (by clear * - hpa_tot hpa1 hcmk_phys; unfold tryDecryptPhysCost at hpa_tot; omega)
        (by clear * - hsa_tot hsa1 hcmk_slots; unfold tryDecryptSlotsCost at hsa_tot; omega)
        fun ms spqrCap pa3 sa3 spqrPtr hspqr_le hspqr_63 hspqr_nz hspqr_bnd hpa3 hsa3 => ?_)
    refine IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
      (b15_blk21_to_9_ok m F K pops ab tailP (CoinsState pl dqTape nextPtr tape) hab
        (BitVec.zeroExtend 64 (v5.truncate 32)) smPtr sretPtr statePtr receiverPtr senderPtr
        spqrPtr dqS dqR dqSm tr ck (pops.trSessionAfter sd) sm smAddrs smPad
        senderName senderDev32 recipientName recipientDev32
        mk0 ms spqrOut spqrCap salt pt pa3 sa3
        hsret48 hsend_nz hsm120 hsmPad hsm_ser_lo hsm_ser_hi hsm_addrs hsm_ct hsnd_sid hrcp_sid
        hvm hctr_lt hmk0_lt hspqr_le hspqr_63 hspqr_nz hspqr_bnd hsalt hmac_ok haes_ok
        (by clear * - hpa_tot hpa1 hpa3 hcmk_phys; unfold tryDecryptPhysCost at hpa_tot; omega)
        (by clear * - hsa_tot hsa1 hsa3 hcmk_slots; unfold tryDecryptSlotsCost at hsa_tot; omega)
        fun pa' sa' hpa' hsa' => ?_)
    dsimp only [tailP, abiCallPost, tryDecryptWithStateSpec]
    rw [heval]; dsimp only; rw [applyTrProto_trSessionAfter_eq tr sd hafter]
    refine Entails.trans (by sep_perm : _ ⊢
      (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full
          { applyTrProto tr sd with pendingPreKey := none, pendingKyberPreKey := none } ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ m.Heap pa' sa') ∗
      ptsToUninit (ab 0) 1408) (sepConj_mono_left _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    refine Entails.trans ?_ (sepExists_intro _ nextPtr)
    refine Entails.trans ?_ (sepExists_intro _ tape)
    rw [pure_eq_emp
          ⟨by clear * - hpa_tot hpa1 hpa3 hpa' hcmk_phys; unfold tryDecryptPhysCost at hpa_tot ⊢; omega,
           by clear * - hsa_tot hsa1 hsa3 hsa' hcmk_slots; unfold tryDecryptSlotsCost at hsa_tot ⊢; omega⟩,
        emp_sepConj]
    exact Entails.rfl

public section

/-- End-to-end AAPCS64 contract for Bug15's mutated `try_decrypt_with_state<Coins>` on the
skipped-key-hit path (`Bug15TryDecryptHitPre`). -/
theorem bug15_try_decrypt_hit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hcode_td : ctx ⊢ CodeAtomLoaded bug15TryDecryptAtom pl)
    (hcode_cmk : ctx ⊢ CodeAtomLoaded bug15ConsumeMkAtom pl)
    (hcode_mkcl : ctx ⊢ CodeAtomLoaded bug15MkCloneAtom pl)
    (hcode_mc : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hrtPl : RuntimePlacement pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_cmk : pl.symAddr
      "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key" =
      pl.atomAddr bug15ConsumeMkAtom.id)
    (hvt : pl.atomAddr bug15FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_161Atom.id ∨
      pl.atomAddr bug15FmtVtableAtomId =
        pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id)
    (hno_ven_td : ∀ off, pl.veneerAt bug15TryDecryptAtom.id off = none)
    (hno_ven_cmk : ∀ off, pl.veneerAt bug15ConsumeMkAtom.id off = none)
    (hno_ven_mkcl : ∀ off, pl.veneerAt bug15MkCloneAtom.id off = none)
    (hfind_idx : ∀ bufPtr theirEkPtr dqEk rcs theirEk,
      AbiCallOk onExit (pl.atomAddr bug15FindRecvChainIdxAtomId) ctx
        (findReceiverChainIndexSpec m.Block bufPtr theirEkPtr .full dqEk rcs theirEk))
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
    (hpred : pops.tryDecryptPred sd sm msgType
        senderName (senderDev32.truncate 8) recipientName (recipientDev32.truncate 8) tape →
      Bug15TryDecryptHitPre F K pops sd sm msgType
        senderName (senderDev32.truncate 8) recipientName (recipientDev32.truncate 8))
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr bug15TryDecryptAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr
        nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32
        recipientName recipientDev32 tape physAvail slotsAvail) :=
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    bug15TryDecryptAtom bug15TryDecryptMachCFG bug15TryDecryptHints
    bug15TryDecryptIR (b15Callees m F K pops)
    (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr
      nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32
      recipientName recipientDev32 tape physAvail slotsAvail)
    7 0 (tdMcsBase m pops)
    hcode_td bug15TryDecrypt_decompiled bug15TryDecrypt_all64
    rfl rfl rfl (by dsimp [tryDecryptWithStateSpec, tryDecryptStackNeed, tdMcsBase, bug15TryDecryptHints]; omega)
    {}
    (b15_callees_ok m F K pops abortPre hrtPl hsym_mc hsym_cmk hcode_cmk hcode_mkcl hcode_mc
      hno_ven_td hno_ven_cmk hno_ven_mkcl hfind_idx hrt hm pext hfmt_ok hmlkem)
    (b15_td_ir_ok m F K pops abortPre hvt sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32 recipientName
      recipientDev32 tape physAvail slotsAvail (pext.tr_session_after_eq sd) hpred)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _
      (by dsimp [tdMcsBase]; omega))

end

end BugInjection.Proofs.Computational.SynSkipKey.Bug15TryDecrypt
