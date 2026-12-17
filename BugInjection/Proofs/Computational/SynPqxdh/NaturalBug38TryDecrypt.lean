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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38Witness -- proof-setup: allow-public-import
import ProofLib.VDec
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import BugInjection.Proofs.Computational.SynSkipKey.VDecTryDecryptKit
import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38TryDecryptDecomp

/-!
# `Natural/Bug38` Mutated `try_decrypt_with_state<Coins>` VDec Proof

Verifies the mutated `try_decrypt_with_state<Coins>` atom in `Natural/Bug38`
(`natural-38-triple-ratchet-decrypt-drops-spqr-state`), where `spqr::recv`'s updated SPQR
state is immediately deallocated (`blk 38..39`) instead of replacing `tr.pqrState`.
Under `natBug38TryDecryptPred` (happy-path `.preKey` decryption with `receiverChains.length ≤ 4`),
proves:
- `natBug38_try_decrypt_with_state_ok`: `tryDecryptWithStateSpec` (3-atom loaded ctx),
- `natBug38_ratchet_try_decrypt_vacuous`: vacuous `.whisper` discharge for the mutated
  `libsignal_cli_ratchet::try_decrypt_with_state` clone.
-/

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38TryDecrypt

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiCallOk Reaches
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim
  sepImp_mp ptsTo_append ptsTo_nil
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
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
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (AesCbcDecResultOwn aes256CbcDecryptSpec)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  messageTypeByte RustVecU8Own OptVecU8Own RustBoxSliceOwn OptBoxSliceOwn
  PublicKeyAt PrivateKeyAt IdentityKeyAt ChainKeyAt OptSenderChainAt
  OptProtoChainKeyOwn ProtoChainData ProtoChainSliceOwn VecProtoChainOwn
  RatchetStateOwn TripleRatchetOwn TripleRatchetResultOwn ProtoSessionData
  SessionStructureOwn ProtocolAddressOwn SignalMessageOwn ResultNeg2AnyErrOwn
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx CoinsState coinsFillUninitSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey serializeProtocolAddresses BoxSliceRegsOwn
  LocalIkResultOwn RemoteIkResultOwn FindRecvChainKeyResultOwn CreateChainResultOwn
  MessageKeysAt ConsumeMessageKeyResultOwn SpqrRecvResultOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool publicKeySerializeSpec privateKeyDerivePubBytesSpec
  identityKeyIsSameAccountSpec signalMessageVerifyMacSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2 (
  sessionStateLocalIkSpec sessionStateRemoteIkSpec clearUnackPreKeyMsgSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  evalMkgGenerateKeys applyTrProto rootKeyCreateChainSpec chainKeyToPbSpec mkgGenerateKeysSpec
  ratchetFindRecvChainKeySpec ratchetConsumeMessageKeySpec trFromSessionStateSpec
  trApplyToSessionStateSpec rawVecGrowOneSpec x25519Drop32CallSpec spqrRecvSpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (protocolAddressFmtSpec)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  pure_eq_emp ofNat64_eq_zero_iff ptsToU64_pair_eq reloc_vecU8 reloc_optChainKey
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  hs_x25519Pubkey_len evalIsSelfSend evalDhRatchetStep evalTryDecryptWithState
  tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed tryDecryptWithStateSpec
  dhRatchetStep_seed_len_lt
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (
  leBytes64_word64_exact leBytes128_word128_exact
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (ProtocolAddrFmtOk)
open LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams (serviceIdParse_length_le_1048576)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok CalleeEnv IRReaches allocasUninit)
open VDec.Lift (
  abiCallSpec abiCallPost calleeEnvOfList calleeEntriesOk_cons calleeEntriesOk_nil
  calleeEntryOk_data liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
)
open BugInjection.Proofs.Computational.SynSkipKey.VDecTryDecryptKit
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38Witness (natBug38TryDecryptPred)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38TryDecryptDecomp (
  natBug38TryDecryptMachCFG natBug38TryDecryptHints natBug38TryDecryptIR
  natBug38TryDecrypt_decompiled natBug38TryDecrypt_all64
)

/-! ## 1. Mutated Atom, 3-Atom Loaded Context, Callee Environment, & Alloca Bounds -/

public section

/-- Mutated `try_decrypt_with_state<Coins>` code atom from `Natural/Bug38`. -/
abbrev natBug38TryDecryptAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom

/-- Minimal 3-atom loaded context for happy-path `Natural/Bug38` `try_decrypt_with_state<Coins>`. -/
@[expose] def NatBug38TryDecryptLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded natBug38TryDecryptAtom pl ∗ CodeAtomLoaded memcpyAtom pl ∗ CoinsCodeCtx pl

instance instSepPersistentNatBug38TryDecryptLoadedCtx (pl : LinkPlacement) :
    SepPersistent (NatBug38TryDecryptLoadedCtx pl) := by
  unfold NatBug38TryDecryptLoadedCtx; infer_instance

end

private theorem nb38_ctx_code {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ NatBug38TryDecryptLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded natBug38TryDecryptAtom pl :=
  Entails.trans h (by unfold NatBug38TryDecryptLoadedCtx; sep_cancel)

private theorem nb38_ctx_memcpy {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ NatBug38TryDecryptLoadedCtx pl) : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
  Entails.trans h (by unfold NatBug38TryDecryptLoadedCtx; sep_cancel)

private theorem nb38_ctx_coins {pl : LinkPlacement} {ctx : SepProp}
    (h : ctx ⊢ NatBug38TryDecryptLoadedCtx pl) : ctx ⊢ CoinsCodeCtx pl :=
  Entails.trans h (by unfold NatBug38TryDecryptLoadedCtx; sep_cancel)

private def nb38Mcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Nat :=
  32 + tdMcsBase m pops

private def nb38Callees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) : CalleeEnv :=
  calleeEnvOfList pl natBug38TryDecryptMachCFG.symSigs
    (tdCommon20Preds!(pl, m, F, K, pops, abortPre,
      fun _ => False, fun _ => False,
      tdX25519DropPred!(pops), tdAddrFmtPred!(pl, m, pops),
      tdMemcpyPred!, fun _ => False, tdCoinsFillPred!(pl)))

private theorem nb38_callees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) (hpl : CliHrmPlacement pl)
    (hctx : ctx ⊢ NatBug38TryDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops)
    (hmlkem : pops.allowMlKem := by trivial) :
    VDec.Lift.CalleeAbiEnv onExit natBug38TryDecryptAtom pl ctx (nb38Mcs m pops)
      natBug38TryDecryptMachCFG.symSigs (nb38Callees m F K pops abortPre)
      natBug38TryDecryptMachCFG.sretSyms := by
  have hmcs : tdMcsBase m pops ≤ nb38Mcs m pops := by dsimp [tdMcsBase, nb38Mcs]; omega
  have hnv : ∀ off, pl.veneerAt natBug38TryDecryptAtom.id off = none := hpl.no_veneers _
  refine tdCommon20CalleeAbiEnv hnv hmcs hpl.runtime hrt hm pext hmlkem ?_
  refine calleeEntriesOk_cons calleeEntryOk_data (calleeEntriesOk_cons calleeEntryOk_data ?_)
  refine calleeEntriesOk_cons (tdEntry_x25519Drop hnv hmcs pext) ?_
  refine calleeEntriesOk_cons (tdEntry_addrFmt hnv hmcs hfmt_ok) ?_
  refine calleeEntriesOk_cons (tdEntry_memcpy hnv (nb38_ctx_memcpy hctx) hpl.sym_memcpy) ?_
  refine calleeEntriesOk_cons calleeEntryOk_data ?_
  exact calleeEntriesOk_cons (tdEntry_coinsFill hnv hmcs (nb38_ctx_coins hctx) hpl.coins)
    calleeEntriesOk_nil

private theorem ab0_off_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    {off len : Nat} (hle : off + len ≤ 1348) :
    (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 :=
  td_ab0_off_bound hab (sz := 1348) rfl hle

private theorem ab0_off_ne_zero {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    {off : Nat} (hle : off < 1348) : ab 0 + BitVec.ofNat 64 off ≠ 0#64 :=
  td_ab0_off_ne_zero hab (sz := 1348) rfl hle

private theorem ab0_align8 {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    {off : Nat} (hmod : off % 8 = 4) (hle : off < 1348) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 :=
  td_ab0_align8 hab (sz := 1348) (baseOff := 28) rfl rfl (by omega) (by omega)

private theorem nb38_allocas_eq (ab : AllocaId → BitVec 64) :
    allocasUninit ab natBug38TryDecryptIR.allocas 0 = ptsToUninit (ab 0) 1348 := by
  simp [natBug38TryDecryptIR, allocasUninit, sepConj_emp]

section StageHelpers

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
  (pops : CliProtocolModelOps) (abortPre : SepProp)
  (ab : AllocaId → BitVec 64) (post : List VDec.IR.Val → SepProp)

/-! ## 2. Stage 1 (`blk 0 -> 1 -> 6 -> 7 -> 8`) & Stage 2a (`blk 8 -> 9 -> 22 -> 30 -> 31 -> 45`) -/

private theorem nb38_blk0_to_8_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    (sretPtr statePtr senderPtr receiverPtr smPtr msgTypeV sessType : BitVec 64)
    (dqS dqR : Dfrac) (sd : ProtoSessionData) (localIk remoteIk : IdentityKey)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (hlik_len : sd.localIdentityPublic.length < 2 ^ 63)
    (hrik_len : sd.remoteIdentityPublic.length < 2 ^ 63)
    (hlik : decodeIdentityKey sd.localIdentityPublic = .ok localIk)
    (hrem_ne : sd.remoteIdentityPublic.isEmpty = false)
    (hrik : decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk)
    (hk8 : ∀ selfW : BitVec 64,
      (selfW.truncate 32 != 0#32) = evalIsSelfSend sd recipientName senderName →
      IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 8
        [.i64 statePtr, .i64 selfW, .i64 sretPtr, .i64 smPtr,
         .i64 (BitVec.zeroExtend 64 (sessType.truncate 32)), .i64 receiverPtr,
         .i64 (BitVec.zeroExtend 64 (msgTypeV.truncate 32))]
        (ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          ptsToUninit (ab 0 + 28#64) 1320 ∗
          SessionStructureOwn m.Block statePtr .full sd ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ Keep)) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 0
      [.i64 sretPtr, .i64 statePtr, .i64 senderPtr, .i64 receiverPtr,
       .i64 smPtr, .i64 msgTypeV, .i64 sessType]
      (ptsToUninit (ab 0) 1348 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ Keep) := by
  ir_enter
  ir_alloca_split (ab 0), [20, 8, 344, 56, 920]
  ir_steps
  ir_call (sessionStateLocalIkSpec m.Block (ab 0 + 372#64) statePtr .full sd pops.callStack)
  · rw [hlik]; dsimp only [LocalIkResultOwn, IdentityKeyAt, PublicKeyAt]
    ir_exists pad23; ir_pure_left ⟨_, h23⟩; ir_pure_left _
    ir_steps; ir_branch_bv heq
    · exfalso; revert heq; decide
    · ir_enter
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      let lb := localIk.publicKey.bytes.toList
      have hlb32 : lb.length = 32 := localIk.publicKey.bytes.toList_length
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        split_ik32_4_3_8_8_8_1 (ab 0 + 373#64) lb hlb32]
      ir_alloca_split (ab 0 + 428#64), [616, 8, 1, 167, 4, 3, 8, 8, 8, 1, 96]
      ir_steps
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        reassoc_ik32_4_3 (ab 0 + 373#64) lb hlb32]
      ir_steps
      rw [leBytes32_word32_exact (by simp [hlb32]),
          show (lb.take 4).take 3 = lb.take 3 by simp [List.take_take]]
      simp only [show BitVec.ofInt 64 1220 = 1220#64 from rfl, BitVec.add_assoc,
        BitVec.reduceAdd, trunc8_zext32]
      ir_alloca_reclaim (ab 0 + 372#64), 56, [1, 3, 4, 8, 8, 8, 1, 23]
      ir_alloca_reclaim (ab 0 + 428#64), 792, [616, 8, 1, 167]
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        (pack_ik32_3_4_8_8_8_1 (ab 0 + 1220#64) localIk
          (ab0_off_bound hab (off := 1220) (len := 32) (by omega)))]
      ir_call (sessionStateRemoteIkSpec m.Block (ab 0 + 372#64) statePtr .full sd pops.callStack)
      · rw [hrem_ne]; simp only [Bool.false_eq_true, ↓reduceIte, hrik, Except.map]
        have heval_eq : evalIsSelfSend sd recipientName senderName =
            isSameAccountBool localIk recipientName remoteIk senderName := by
          unfold evalIsSelfSend; rw [hlik, hrem_ne, hrik]; rfl
        dsimp only [RemoteIkResultOwn, IdentityKeyAt, PublicKeyAt]
        ir_exists pad22; ir_pure_left ⟨_, h22⟩; ir_pure_left _
        ir_steps; ir_branch_bv hne
        · ir_enter
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          let rb := remoteIk.publicKey.bytes.toList
          have hrb32 : rb.length = 32 := remoteIk.publicKey.bytes.toList_length
          ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
            split_ik32_4_2_8_8_1_8_1 (ab 0 + 374#64) rb hrb32]
          ir_alloca_split (ab 0 + 28#64), [296, 8, 1, 39]
          ir_alloca_split (ab 0 + 428#64), [488, 4, 2, 298]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_steps; ir_branch_bv hbit
          · exfalso; revert hbit; decide
          · ir_enter
            ir_alloca_reclaim (ab 0 + 372#64), 56, [1, 1, 4, 2, 8, 8, 1, 8, 1, 22]
            ir_alloca_split (ab 0 + 372#64), [8, 1, 47]
            ir_alloca_split (ab 0 + 28#64), [4, 2, 1, 8, 8, 8, 1, 264]
            ir_steps
            ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
              (reassoc_ik32_8_1 (ab 0 + 372#64) ((rb.drop 6).take 8) ((rb.drop 14).take 8)
                (by simp [hrb32]) (by simp [hrb32]))]
            ir_steps
            simp only [BitVec.add_assoc, trunc8_zext32, trunc16_zext32]
            ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
              (pack_ik32_4_2_1_8_8_8_1 (ab 0 + 28#64) remoteIk
                (ab0_off_bound hab (off := 28) (len := 32) (by omega)))]
            ir_sep_rw [show ptsTo (ab 0 + 1220#64) .full lb ⊢
                IdentityKeyAt (ab 0 + 1220#64) .full localIk from
              pure_sepConj_intro_left (ab0_off_bound hab (off := 1220) (len := 32) (by omega)) Entails.rfl]
            ir_call (identityKeyIsSameAccountSpec m.Block (ab 0 + 1220#64) receiverPtr (ab 0 + 28#64)
                senderPtr .full dqR .full dqS localIk recipientName recipientDev32 remoteIk
                senderName senderDev32) with resW
            · ir_pure_left hresW; ir_steps
              dsimp only [IdentityKeyAt, PublicKeyAt]; ir_pure_left _; ir_pure_left _
              have _ := localIk.publicKey.bytes.toList_length
              have _ := remoteIk.publicKey.bytes.toList_length
              ir_alloca_reclaim (ab 0 + 28#64), 1320,
                [32, 264, 8, 1, 39, 1, 8, 47, 488, 4, 2, 298, 32, 96]
              exact IRReaches.conseq (by sep_perm)
                (hk8 (BitVec.zeroExtend 64 (resW.truncate 32))
                  (by rw [heval_eq]; exact zext64_trunc32_bne0_of_eq resW _ hresW))
            · exact ⟨rfl, rfl, rfl, rfl⟩
        · exfalso; revert hne; decide
      · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 372) (len := 56) (by omega), hrik_len⟩
  · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 56) (by omega), hlik_len⟩

private theorem nb38_blk8_to_45_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    (statePtr selfW sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64)
    (dqSm : Dfrac) (sd : ProtoSessionData) (selfS : Bool)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1 : List (BitVec 8)) (recvCk : ChainKey)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (pa sa : Nat)
    (hself : (selfW.truncate 32 != 0#32) = selfS)
    (htr : pops.trExtract sd selfS = .ok tr)
    (hfind : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey)
      sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk))
    (hpa : 2 * pops.callPhys ≤ pa) (hsa : 2 * pops.callSlots ≤ sa)
    (hrc_ex : (∃ tr', pops.trExtract sd selfS = .ok tr') →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain)
    (hk45 : ∀ pa2 sa2, pa - 2 * pops.callPhys ≤ pa2 → sa - 2 * pops.callSlots ≤ sa2 →
      IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 45
        [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr]
        (ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 4 ∗
          ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗ ptsToU32 (ab 0 + 12#64) .full sm.counter ∗
          ptsToUninit (ab 0 + 16#64) 4 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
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
          ptsToUninit (ab 0 + 292#64) 80 ∗
          CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk1, recvCk)) ∗
          ptsToUninit (ab 0 + 444#64) 904 ∗
          SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
          SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗ m.Heap pa2 sa2 ∗ Keep)) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 8
      [.i64 statePtr, .i64 selfW, .i64 sretPtr, .i64 smPtr,
       .i64 sessType32, .i64 receiverPtr, .i64 msgType32]
      (ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 20 ∗
        ptsToU64 (ab 0 + 20#64) .full senderPtr ∗ ptsToUninit (ab 0 + 28#64) 1320 ∗
        SessionStructureOwn m.Block statePtr .full sd ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗ m.Heap pa sa ∗ Keep) := by
  ir_enter
  ir_alloca_split (ab 0 + 28#64), [344, 264, 584, 32, 16, 80]
  ir_call (trFromSessionStateSpec m.Heap m.Block pops.trExtract pops.trSessionAfter
      (ab 0 + 372#64) statePtr sd selfS pa sa pops.callPhys pops.callSlots pops.callStack)
  · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
    rw [htr]; dsimp only [TripleRatchetResultOwn]
    ir_open_inv (reloc_tripleRatchet_word0 m.Block tr (ab 0 + 372#64) (ab 0 + 28#64)
        (ab0_off_bound hab (off := 28) (len := 264) (by omega))) as ⟨w0, tr256, hw0_ne, htr256⟩
    ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      split_ptsTo_256_16x16 (ab 0 + 380#64) tr256 htr256]
    ir_steps; ir_branch_bv heq
    · exact False.elim (vecNoneNiche_elim hw0_ne heq)
    · ir_enter
      ir_alloca_split (ab 0), [12, 4, 4]
      ir_alloca_split (ab 0 + 28#64), [8, 32, 32, 32, 32, 16, 16, 16, 16, 16, 16, 16, 16, 80]
      ir_alloca_split (ab 0 + 636#64), [8, 8, 4, 1, 3, 560]
      dsimp only [SmUnpacked]
      ir_steps; ir_steps
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      repeat rw [leBytes128_word128_exact (by simp [htr256])]
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        (split_ptsTo_256_16x16 (ab 0 + 36#64) tr256 htr256).symm]
      ir_sep_rw [sepImp_mp (ptsToU64 (ab 0 + 28#64) .full w0 ∗ ptsTo (ab 0 + 36#64) .full tr256)
        (TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr)]
      ir_alloca_reclaim (ab 0 + 372#64), 40, [8, 16, 16]
      ir_alloca_reclaim (ab 0 + 412#64), 936,
        [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 4, 1, 3, 560, 16, 16, 16, 80]
      dsimp only [TripleRatchetOwn]; ir_pure_left _
      ir_call (ratchetFindRecvChainKeySpec m.Block (ab 0 + 372#64) (ab 0 + 28#64) (smPtr + 56#64)
          .full dqSm tr.ratchet sm.senderRatchetKey pops.callStack)
      · rw [hfind]; dsimp only [FindRecvChainKeyResultOwn]
        ir_exists tail36; ir_pure_left ⟨_, ht36⟩
        ir_steps; ir_branch_bv hne
        · ir_enter
          ir_alloca_split (ab 0), [4, 8]
          ir_alloca_split (ab 0 + 412#64), [424, 16, 496]
          ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
            split_ptsTo_36_4_8_4_4_16 (ab 0 + 376#64) tail36 ht36]
          simp only [BitVec.add_assoc]
          ir_steps; ir_branch_bv hne1
          · ir_alloca_reclaim (ab 0 + 292#64), 1056, [80, 4, 4, 8, 4, 4, 16, 424, 16, 496]
            ir_enter
            dsimp only [RatchetStateOwn]; ir_exists pad; ir_pure_left ⟨_, hpad⟩
            rw [hsc]; simp only [BitVec.add_assoc]
            ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
              unfold_optSenderChain_some (ab 0 + 52#64) oldSc]
            ir_steps; ir_branch_bv htag1
            · exfalso; revert htag1; decide
            · ir_enter
              let skBs := oldSc.ratchetKey.privateKey.bytes.toList
              have hsk32 : skBs.length = 32 := oldSc.ratchetKey.privateKey.bytes.toList_length
              let rkBs := keyToBytes32 tr.ratchet.rootKey
              have hrk32 : rkBs.length = 32 := by simp [rkBs, keyToBytes32]
              ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                (ptsTo_split2 (p := ab 0 + 88#64) (dq := .full) (bs := skBs) (n := 16) (by omega) (by omega))]
              ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                (ptsTo_split2 (p := ab 0 + 156#64) (dq := .full) (bs := rkBs) (n := 16) (by omega) (by omega))]
              ir_alloca_split (ab 0 + 292#64), [80, 72, 408, 16, 16, 16, 16, 432]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              ir_steps
              repeat rw [leBytes128_word128_exact (by simp [hsk32, hrk32])]
              ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                join_ptsTo_32_16_16 (ab 0 + 852#64) skBs hsk32]
              ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                join_ptsTo_32_16_16 (ab 0 + 88#64) skBs hsk32]
              ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                join_ptsTo_32_16_16 (ab 0 + 884#64) rkBs hrk32]
              ir_sep_rw [show ptsTo (ab 0 + 852#64) .full skBs ⊢
                  PrivateKeyAt (ab 0 + 852#64) .full oldSc.ratchetKey.privateKey from
                pure_sepConj_intro_left (ab0_off_bound hab (off := 852) (len := 32) (by omega)) Entails.rfl]
              ir_call (rootKeyCreateChainSpec m.Heap m.Block pops.createChainEval (ab 0 + 372#64)
                  (ab 0 + 884#64) (smPtr + 0x38#64) (ab 0 + 852#64) .full dqSm .full rkBs
                  sm.senderRatchetKey oldSc.ratchetKey.privateKey pa1 sa1
                  pops.callPhys pops.callSlots pops.callStack)
              · ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
                dsimp only [PrivateKeyAt]; ir_pure_left _
                ir_alloca_reclaim (ab 0 + 444#64), 904, [408, 32, 32, 432]
                rw [hcc1]; dsimp only [CreateChainResultOwn]; ir_pure_left ⟨hb72, hrk1⟩
                ir_steps; ir_branch_bv hbit
                · simp only [BitVec.add_assoc, BitVec.reduceAdd]
                  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                    (pack_optSenderChain_some_raw (ab 0 + 52#64) oldSc
                      (ab0_off_bound hab (off := 52) (len := 104) (by omega)))]
                  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                    pack_createChainResult_ok m.Block (ab 0 + 372#64) rk1 recvCk hb72 hrk1]
                  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                    ptsTo_zero32_of_two128 (ab 0 + 156#64)]
                  ir_sep_rw [reclaim_ptsTo (p := ab 0 + 200#64) (n := 4) hpad]
                  exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
                    (hk45 pa2 sa2 (by omega) (by omega))
                · exfalso; revert hbit; decide
              · exact ⟨rfl, rfl, rfl, rfl, ab0_off_ne_zero hab (off := 884) (by omega), hrk32,
                  ab0_off_bound hab (off := 884) (len := 32) (by omega),
                  by have h8 := ab0_align8 hab (off := 372) (by decide) (by omega); omega,
                  ab0_off_bound hab (off := 372) (len := 72) (by omega), by omega, by omega⟩
          · exfalso; revert hne1; decide
        · exfalso; revert hne; decide
      · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 372) (len := 40) (by omega)⟩
  · exact ⟨rfl, rfl, hself, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 264) (by omega), by omega, by omega⟩

/-! ## 3. Stage 2b: DH Ratchet Step (`blk 45 -> 46 -> 52 -> 61..71 -> 75 -> 24`, no eviction) -/

private theorem nb38_blk69_to_24_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    (smPtr sretPtr statePtr receiverPtr senderPtr newBuf serPtr rcBuf' : BitVec 64)
    (msgType32 smCtr prevCtr : BitVec 32)
    (tr : TripleRatchet (List (BitVec 8))) (theirEk newPub : PublicKey) (newPriv : PrivateKey)
    (rk2 : List (BitVec 8)) (sendCk recvCk : ChainKey) (rcCap' pa4 sa4 : Nat)
    (hrk2 : rk2.length = 32) (hrcs_le4 : tr.ratchet.receiverChains.length ≤ 4)
    (hnb_nz : newBuf ≠ 0#64) (hnb_bnd : newBuf.toNat + 33 ≤ 2 ^ 64) (hser_nz : serPtr ≠ 0#64)
    (hlt_cap : tr.ratchet.receiverChains.length < rcCap')
    (hc63' : rcCap' < 2 ^ 63) (h104' : 104 * rcCap' < 2 ^ 63)
    (hbnz' : rcBuf' ≠ 0#64) (hbal' : rcBuf'.toNat % 8 = 0)
    (hbbnd' : rcBuf'.toNat + 104 * rcCap' ≤ 2 ^ 64)
    (hk24 :
      let rs' : RatchetState :=
        { tr.ratchet with
          rootKey := bytesToKey32 rk2
          senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
          receiverChains := tr.ratchet.receiverChains ++ [⟨theirEk, some recvCk, []⟩]
          previousCounter := prevCtr }
      IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 24
        [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
         .i64 smPtr, .i64 (BitVec.zeroExtend 64 msgType32), .i64 sretPtr, .i64 statePtr]
        (ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
          ptsToU32 (ab 0 + 12#64) .full smCtr ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
          ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs' } ∗
          ptsToUninit (ab 0 + 292#64) 368 ∗
          ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
          ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
          ptsToUninit (ab 0 + 692#64) 656 ∗ m.Heap pa4 sa4 ∗ Keep)) :
    let oldChs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 69
      [.i64 (BitVec.ofNat 64 oldChs.length), .i64 newBuf, .i64 33#64, .i64 serPtr,
       .i32 (word32OfBytesLE (((keyToBytes32 sendCk.key).drop 16).take 4) 0),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
       .i64 smPtr, .i64 sretPtr, .i64 statePtr]
      (ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap') ∗
        ptsToU64 (ab 0 + 36#64) .full rcBuf' ∗
        ptsToU64 (ab 0 + 44#64) .full (BitVec.ofNat 64 oldChs.length) ∗
        ProtoChainSliceOwn m.Block rcBuf' .full oldChs ∗
        ptsToUninit (rcBuf' + BitVec.ofNat 64 (104 * oldChs.length))
          (104 * (rcCap' - oldChs.length)) ∗
        m.Block rcBuf' (104 * rcCap') ∗
        OptProtoChainKeyOwn m.Block (ab 0 + 372#64) .full (some (.ofChainKey recvCk)) ∗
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
        ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 404#64) 560 ∗
        ptsTo (ab 0 + 964#64) .full newPub.bytes.toList ∗
        ptsTo (ab 0 + 996#64) .full newPriv.bytes.toList ∗
        ptsToUninit (ab 0 + 1028#64) 128 ∗
        ptsTo (ab 0 + 1156#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
        ptsTo (ab 0 + 1172#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
        ptsTo (ab 0 + 1188#64) .full ((keyToBytes32 sendCk.key).drop 20 ++ leBytes32 sendCk.index) ∗
        ptsTo (ab 0 + 1204#64) .full ((keyToBytes32 sendCk.key).take 16) ∗
        ptsToUninit (ab 0 + 1220#64) 128 ∗ m.Heap pa4 sa4 ∗ Keep) := by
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
    (ab 0 + 372#64) (elemPtr + 72#64) (by bv_omega)) as ⟨ckBs, hckBs⟩
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (ptsTo_split2 (p := ab 0 + 372#64) (dq := .full) (bs := ckBs) (n := 16) (by omega) (by omega))]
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
    ir_alloca_reclaim (ab 0 + 372#64), 32, [16, 16]
    ir_enter
    have hser33 : theirEk.serialize.length = 33 := by
      unfold PublicKey.serialize; simp [theirEk.bytes.toList_length]
    ir_sep_rw [reclaim_ptsTo (p := serPtr) (n := 33) hser33]
    ir_call (freeBlockNoRefundSpec m.Heap m.Block serPtr 33 pa4 sa4 m.freeStackNeed)
    · ir_steps
      have hlen1 : BitVec.ofNat 64 oldChs.length + OfNat.ofNat 1 =
          BitVec.ofNat 64 (oldChs.length + 1) := by bv_omega
      rw [hlen1]
      ir_enter; ir_steps; ir_branch_bv hlt6
      · have happ_map : (tr.ratchet.receiverChains ++ [newRc]).map ProtoChainData.ofReceiverChain =
            oldChs ++ [newCh] := by simp [oldChs, newCh]
        ir_sep_rw [by
          have h := pack_vecProtoChain m.Block (ab 0 + 28#64) rcBuf' (oldChs ++ [newCh]) rcCap'
            (ab0_off_bound hab (off := 28) (len := 24) (by omega))
            (by simp; omega) (by omega) hc63' h104' hbnz' hbal' hbbnd'
          exact Entails.trans
            (by simpa only [List.length_append, List.length_singleton,
              BitVec.add_assoc, BitVec.reduceAdd] using h)
            (Entails.of_eq (congrArg (VecProtoChainOwn m.Block (ab 0 + 28#64) .full) happ_map.symm))]
        ir_alloca_reclaim (ab 0 + 292#64), 672, [80, 32, 560]
        ir_enter
        let npb := newPub.bytes.toList; let nsb := newPriv.bytes.toList
        let sckb := keyToBytes32 sendCk.key; let rckb := keyToBytes32 recvCk.key
        have hnp32 : npb.length = 32 := newPub.bytes.toList_length
        have hns32 : nsb.length = 32 := newPriv.bytes.toList_length
        have hsck32 : sckb.length = 32 := by simp [sckb, keyToBytes32]
        have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
        ir_sep_rw [ptsTo_split2 (p := ab 0 + 964#64) (bs := npb) (n := 16) (by omega) (by omega)]
        ir_sep_rw [ptsTo_split2 (p := ab 0 + 996#64) (bs := nsb) (n := 16) (by omega) (by omega)]
        ir_alloca_split (ab 0 + 52#64), [4, 16, 16, 16, 16, 16, 4, 16]
        ir_alloca_split (ab 0 + 292#64), [368, 16, 16, 272]
        ir_alloca_split (ab 0 + 1028#64), [16, 32, 32, 16, 32]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        ir_steps
        repeat rw [leBytes128_word128_exact (by simp [hnp32, hns32, leBytes32])]
        ir_sep_rw [reclaim_ptsTo (p := ab 0) (n := 4) (by rfl : (leBytes32 msgType32).length = 4)]
        ir_alloca_reclaim (ab 0 + 692#64), 656,
          [272, 16, 16, 16, 16, 16, 32, 32, 16, 32, 16, 16, 16, 16, 128]
        ir_materialize_uninit (ab 0 + 200#64), pad4, hpad4
        ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
          (pack_tripleRatchet_newSc m.Block (ab 0 + 28#64) tr newPub newPriv rk2 sendCk
            (tr.ratchet.receiverChains ++ [newRc]) prevCtr pad4
            (ab0_off_bound hab (off := 28) (len := 264) (by omega)) hrk2 hpad4)]
        exact IRReaches.conseq (by sep_perm) hk24
      · exfalso
        have hnot : ¬((BitVec.ofNat 64 (oldChs.length + 1)).toNat < 6) := fun h =>
          absurd (by simpa [BitVec.lt_def] using h) (by simpa using hlt6)
        rw [ofNat64_toNat (by omega)] at hnot; omega

private theorem nb38_blk52_to_24_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    (smPtr sretPtr statePtr receiverPtr senderPtr : BitVec 64) (dqSm : Dfrac)
    (msgType32 smCtr : BitVec 32) (tr : TripleRatchet (List (BitVec 8)))
    (oldSc : SenderChain) (theirEk newPub : PublicKey) (newPriv : PrivateKey)
    (rk2 : List (BitVec 8)) (sendCk recvCk : ChainKey) (pa1 sa1 : Nat)
    (hrk2 : rk2.length = 32) (hrcs_le4 : tr.ratchet.receiverChains.length ≤ 4)
    (hpa1 : pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa1)
    (hsa1 : pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa1)
    (hk24 : ∀ pa' sa',
      pa1 - (pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa' →
      sa1 - (pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa' →
      let rs' : RatchetState :=
        { tr.ratchet with
          rootKey := bytesToKey32 rk2
          senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
          receiverChains := tr.ratchet.receiverChains ++ [⟨theirEk, some recvCk, []⟩]
          previousCounter :=
            if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32 }
      IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 24
        [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
         .i64 smPtr, .i64 (BitVec.zeroExtend 64 msgType32), .i64 sretPtr, .i64 statePtr]
        (ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
          ptsToU32 (ab 0 + 12#64) .full smCtr ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
          ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs' } ∗
          ptsToUninit (ab 0 + 292#64) 368 ∗
          ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
          ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
          ptsToUninit (ab 0 + 692#64) 656 ∗
          PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ m.Heap pa' sa' ∗ Keep)) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 52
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
        ptsToUninit (ab 0 + 292#64) 80 ∗
        ptsToU32 (ab 0 + 372#64) .full 0#32 ∗ ptsTo (ab 0 + 376#64) .full rk2 ∗
        ptsTo (ab 0 + 408#64) .full (keyToBytes32 sendCk.key) ∗
        ptsToU32 (ab 0 + 440#64) .full sendCk.index ∗
        ptsToUninit (ab 0 + 444#64) 472 ∗
        ptsTo (ab 0 + 916#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
        ptsToU32 (ab 0 + 932#64) .full (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0) ∗
        ptsTo (ab 0 + 936#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
        ptsToUninit (ab 0 + 952#64) 12 ∗
        ptsTo (ab 0 + 964#64) .full newPub.bytes.toList ∗
        ptsTo (ab 0 + 996#64) .full newPriv.bytes.toList ∗
        ptsToUninit (ab 0 + 1028#64) 16 ∗ ptsToUninit (ab 0 + 1044#64) 80 ∗
        ptsToUninit (ab 0 + 1124#64) 32 ∗
        ptsTo (ab 0 + 1156#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
        ptsTo (ab 0 + 1172#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
        ptsToUninit (ab 0 + 1188#64) 32 ∗ ptsToUninit (ab 0 + 1220#64) 32 ∗
        ptsToUninit (ab 0 + 1252#64) 96 ∗
        PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ m.Heap pa1 sa1 ∗ Keep) := by
  ir_enter
  let sckb := keyToBytes32 sendCk.key
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    unfold_optSenderChain_some (ab 0 + 52#64) oldSc]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    split_bytes32_4_8_16_4 (ab 0 + 376#64) rk2 hrk2]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    split_ck36_16_4_16 (ab 0 + 408#64) sendCk]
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
    have hserLen33 : serLen = 33#64 := hserLen; subst hserLen33
    ir_steps; ir_branch_bv hbit
    · ir_enter; ir_steps; ir_branch_bv hz33
      · exfalso; revert hz33; decide
      · ir_enter; ir_steps
        ir_call rustNoAllocShimSpec
        · ir_steps
          ir_call (tdAllocSpec m.Heap m.Block 33 1
              (pa1 - mallocPhysCost 33) (sa1 - mallocSlotsCost 33) m.mallocStackNeed) with newBuf
          · ir_pure_left ⟨hnb_nz, _, hnb_bnd⟩
            ir_steps; ir_branch_bv hnz_b
            · exfalso; rw [beq_iff_eq] at hnz_b; exact hnb_nz hnz_b
            · ir_enter; ir_steps
              rw [hser33]; simp only [Nat.reduceEqDiff, ↓reduceIte]
              ir_call (memcpyUninitSpec .full theirEk.serialize) with _mc
              · ir_steps; ir_enter
                ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                  (pack_ck36_16_4_16 (ab 0 + 916#64) recvCk
                    (ab0_off_bound hab (off := 916) (len := 36) (by omega)))]
                ir_alloca_reclaim (ab 0 + 372#64), 72, [4, 4, 8, 16, 4, 16, 4, 16]
                ir_alloca_split (ab 0 + 372#64), [32, 40]
                ir_call (chainKeyToPbSpec m.Heap m.Block (ab 0 + 372#64) (ab 0 + 916#64) .full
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
                  let hgo69 := fun rcCap' rcBuf' pa4 sa4 hlt hc63' h104' hbnz' hbal' hbbnd'
                      (hpa4 : pa3 - pops.callPhys ≤ pa4) (hsa4 : sa3 - pops.callSlots ≤ sa4) =>
                    nb38_blk69_to_24_ok m F K pops abortPre ab post
                      (PublicKeyAt (smPtr + 0x38#64) dqSm theirEk ∗ Keep) hab smPtr sretPtr
                      statePtr receiverPtr senderPtr newBuf serPtr rcBuf' msgType32 smCtr prevCtr
                      tr theirEk newPub newPriv rk2 sendCk recvCk rcCap' pa4 sa4 hrk2 hrcs_le4
                      hnb_nz hnb_bnd hserNz hlt hc63' h104' hbnz' hbal' hbbnd'
                      (IRReaches.conseq (by sep_perm) (hk24 pa4 sa4 (by omega) (by omega)))
                  have hold_len : oldChs.length = tr.ratchet.receiverChains.length := List.length_map ..
                  have h36_n : ab 0 + (OfNat.ofNat 28 + OfNat.ofNat 8) = ab 0 + 36#64 := by bv_omega
                  have h44_n : ab 0 + (OfNat.ofNat 28 + OfNat.ofNat 16) = ab 0 + 44#64 := by bv_omega
                  have h1204_n : ab 0 + (OfNat.ofNat 1188 + OfNat.ofNat 16) = ab 0 + 1204#64 := by bv_omega
                  ir_branch_bv hne_cap
                  all_goals
                    ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
                      reclaim_optSenderChain_parts (ab 0 + 52#64) oldSc]
                    ir_sep_rw [reclaim_chainKeyAt (ab 0 + 916#64) recvCk]
                    ir_alloca_reclaim (ab 0 + 404#64), 560, [40, 472, 36, 12]
                    ir_alloca_reclaim (ab 0 + 1028#64), 128, [16, 80, 32]
                    ir_alloca_reclaim (ab 0 + 1220#64), 128, [32, 96]
                  · have hlt_c : tr.ratchet.receiverChains.length < rcCap := by
                      have hne' : oldChs.length ≠ rcCap := fun heq => by
                        simp [oldChs] at heq; simp [heq] at hne_cap
                      simp only [List.length_map] at hle_rc; rw [hold_len] at hne'; omega
                    have hcnz : rcCap ≠ 0 := by omega
                    simp only [hcnz, ↓reduceIte, zext64_trunc32, BitVec.add_assoc, h36_n, h44_n, h1204_n]
                    exact IRReaches.conseq (by dsimp only [oldChs, prevCtr, pa3, sa3, sckb]; sep_perm)
                      (hgo69 rcCap rcBuf pa3 sa3 hlt_c hcap63 h104 hbnz hbal hbbnd (by omega) (by omega))
                  · ir_enter
                    have heq_c : oldChs.length = rcCap := by
                      have hbv : BitVec.ofNat 64 tr.ratchet.receiverChains.length = BitVec.ofNat 64 rcCap := by
                        simpa [List.length_map] using hne_cap
                      have ht := congrArg BitVec.toNat hbv
                      rw [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at ht; omega
                    simp only [BitVec.add_assoc, h36_n, h44_n, h1204_n]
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
                        (hgo69 newCap newBuf' pa4 sa4 (by omega) hnc63 hnc104 hnb_nz' hnb_al' hnb_bnd' hpa4 hsa4)
                    · exact ⟨rfl, ab0_align8 hab (by decide) (by omega),
                        ab0_off_bound hab (off := 28) (len := 16) (by omega),
                        by decide, by omega, by omega, by omega, by omega⟩
                · exact ⟨rfl, rfl, ab0_off_bound hab (off := 372) (len := 32) (by omega),
                    by omega, by omega⟩
          · exact ⟨rfl, rfl, by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide,
              by omega, by omega⟩
    · exfalso; revert hbit; decide
  · exact ⟨rfl, by omega, by omega⟩

private theorem nb38_blk45_to_24_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr nextPtr : BitVec 64)
    (dqSm dqTape : Dfrac) (tr : TripleRatchet (List (BitVec 8)))
    (oldSc : SenderChain) (rk1 : List (BitVec 8)) (recvCk : ChainKey) (rs1 : RatchetState)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (tape : List (BitVec 8)) (pa sa : Nat)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey)
      sm.senderRatchetKey oldSc.ratchetKey.privateKey = .ok (rk1, recvCk))
    (hdh_some : evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs1, recvCk))
    (htape32 : 32 ≤ tape.length) (hrcs_le4 : tr.ratchet.receiverChains.length ≤ 4)
    (hpa : 2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32 ≤ pa)
    (hsa : 2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32 ≤ sa)
    (hevict : pops.dhRatchetEvict = true)
    (hk24 : ∀ pa' sa',
      pa - (2 * pops.callPhys + 2 * mallocPhysCost 33 + mallocPhysCost 32) ≤ pa' →
      sa - (2 * pops.callSlots + 2 * mallocSlotsCost 33 + mallocSlotsCost 32) ≤ sa' →
      IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 24
        [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 recvCk.key).drop 16).take 4) 0)),
         .i64 smPtr, .i64 (BitVec.zeroExtend 64 (msgType32.truncate 32)), .i64 sretPtr, .i64 statePtr]
        (ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 4 ∗
          ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗ ptsToU32 (ab 0 + 12#64) .full sm.counter ∗
          ptsToUninit (ab 0 + 16#64) 4 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          TripleRatchetOwn m.Block (ab 0 + 28#64) .full { tr with ratchet := rs1 } ∗
          ptsToUninit (ab 0 + 292#64) 368 ∗
          ptsTo (ab 0 + 660#64) .full ((keyToBytes32 recvCk.key).drop 20 ++ leBytes32 recvCk.index) ∗
          ptsTo (ab 0 + 676#64) .full ((keyToBytes32 recvCk.key).take 16) ∗
          ptsToUninit (ab 0 + 692#64) 656 ∗
          SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
          CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
          m.Heap pa' sa' ∗ Keep)) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 45
      [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr]
      (ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 4 ∗
        ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗ ptsToU32 (ab 0 + 12#64) .full sm.counter ∗
        ptsToUninit (ab 0 + 16#64) 4 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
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
        ptsToUninit (ab 0 + 292#64) 80 ∗
        CreateChainResultOwn m.Block (ab 0 + 372#64) .full (.ok (rk1, recvCk)) ∗
        ptsToUninit (ab 0 + 444#64) 904 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        CoinsState pl dqTape nextPtr tape ∗ m.Heap pa sa ∗ Keep) := by
  ir_enter
  dsimp only [CreateChainResultOwn, ChainKeyAt]; ir_pure_left ⟨_, hrk1⟩; ir_pure_left _
  let rckb := keyToBytes32 recvCk.key
  have hrck32 : rckb.length = 32 := by simp [rckb, keyToBytes32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    split_bytes32_4_8_16_4 (ab 0 + 376#64) rk1 hrk1]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    split_ck36_16_4_16 (ab 0 + 408#64) recvCk]
  ir_alloca_split (ab 0 + 444#64),
    [472, 16, 4, 16, 12, 16, 48, 16, 80, 4, 8, 16, 4, 32, 32, 16, 16, 96]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  repeat rw [leBytes128_word128_exact (by simp [hrk1, leBytes32])]
  ir_alloca_reclaim (ab 0 + 372#64), 32, [4, 4, 8, 16]
  ir_steps
  ir_alloca_reclaim (ab 0 + 372#64), 32, [16, 16]
  ir_call (coinsFillUninitSpec pl dqTape (ab 0 + 372#64) nextPtr 32 tape)
  · rcases coinsDraw_32_eq htape32 with ⟨hdraw, hmin⟩
    rw [hdraw, hmin]
    have hraw32 : (tape.take 32).length = 32 := by simp [htape32]
    let cl := (clampScalar ⟨tape.take 32, hraw32⟩).toList
    have hcl32 : cl.length = 32 := (clampScalar ⟨tape.take 32, hraw32⟩).toList_length
    ir_sep_rw [ptsTo_split_1_30_1 (ab 0 + 372#64) (tape.take 32) hraw32]
    ir_steps
    simp only [BitVec.add_assoc, and32_0xf8_clamp, bfm32_0_5_clamp]
    ir_sep_rw [clampScalar_merge_1_30_1 (ab 0 + 372#64) (tape.take 32) hraw32]
    ir_sep_rw [ptsTo_split2 (p := ab 0 + 372#64) (bs := cl) (n := 16) (by omega) (by omega)]
    ir_alloca_reclaim (ab 0 + 1220#64), 32, [16, 16]
    simp only [BitVec.add_assoc]
    ir_steps; ir_enter
    ir_alloca_split (ab 0 + 980#64), [16, 32]
    ir_alloca_reclaim (ab 0 + 964#64), 32, [16, 16]
    ir_call (privateKeyDerivePubBytesSpec (ab 0 + 964#64) (ab 0 + 1220#64) .full cl pops.callStack)
    · ir_sep_rw [ptsTo_split2 (p := ab 0 + 1220#64) (bs := cl) (n := 16) (by omega) (by omega)]
      simp only [BitVec.add_assoc]
      ir_steps
      simp only [BitVec.add_assoc]
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        join_ptsTo_32_16_16 (ab 0 + 1220#64) cl hcl32]
      ir_call (x25519Drop32CallSpec pops.callStack (ab 0 + 1220#64) cl)
      · let newPriv : PrivateKey := ⟨clampScalar ⟨tape.take 32, hraw32⟩⟩
        let newPub : PublicKey := ⟨⟨x25519Pubkey cl, hs_x25519Pubkey_len cl⟩⟩
        ir_sep_rw [show ptsTo (ab 0 + 996#64) .full cl ⊢
            PrivateKeyAt (ab 0 + 996#64) .full newPriv from
          pure_sepConj_intro_left (ab0_off_bound hab (off := 996) (len := 32) (by omega)) Entails.rfl]
        ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
          (split_bytes32_4_8_16_4 (ab 0 + 1124#64) rk1 hrk1).symm]
        ir_alloca_reclaim (ab 0 + 372#64), 72, [16, 16, 4, 16, 4, 16]
        ir_steps
        dsimp only [SmUnpacked]
        ir_call (rootKeyCreateChainSpec m.Heap m.Block pops.createChainEval (ab 0 + 372#64)
            (ab 0 + 1124#64) (smPtr + 0x38#64) (ab 0 + 996#64) .full dqSm .full rk1
            sm.senderRatchetKey newPriv pa sa pops.callPhys pops.callSlots pops.callStack)
        · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
          dsimp only [PrivateKeyAt]; ir_pure_left _
          cases hcc2 : pops.createChainEval rk1 sm.senderRatchetKey newPriv with
          | error _ =>
            exfalso; unfold evalDhRatchetStep at hdh_some
            rw [hsc] at hdh_some; dsimp only at hdh_some
            rw [hcc1] at hdh_some; dsimp only at hdh_some
            simp only [hraw32, ↓reduceDIte] at hdh_some
            dsimp only [newPriv] at hcc2; rw [hcc2] at hdh_some; cases hdh_some
          | ok pair2 =>
            rcases pair2 with ⟨rk2, sendCk⟩
            dsimp only [CreateChainResultOwn, ChainKeyAt]; ir_pure_left ⟨_, hrk2⟩; ir_pure_left _
            ir_steps; ir_branch_bv hne
            · have hrs1_eq : { tr.ratchet with
                  rootKey := bytesToKey32 rk2
                  senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
                  receiverChains := tr.ratchet.receiverChains ++ [⟨sm.senderRatchetKey, some recvCk, []⟩]
                  previousCounter :=
                    if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32 } = rs1 := by
                unfold evalDhRatchetStep at hdh_some
                rw [hsc] at hdh_some; dsimp only at hdh_some
                rw [hcc1] at hdh_some; dsimp only at hdh_some
                simp only [hraw32, ↓reduceDIte] at hdh_some
                dsimp only [newPriv] at hcc2; rw [hcc2] at hdh_some
                dsimp only at hdh_some; rw [hevict] at hdh_some
                simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdh_some
                let newRc : ReceiverChain := ⟨sm.senderRatchetKey, some recvCk, []⟩
                have hdrop0 : (tr.ratchet.receiverChains ++ [newRc]).drop
                    ((tr.ratchet.receiverChains ++ [newRc]).length - 5) =
                    tr.ratchet.receiverChains ++ [newRc] := by
                  rw [Nat.sub_eq_zero_of_le (by simp; omega), List.drop_zero]
                rw [hdrop0] at hdh_some; exact hdh_some.1
              ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1028#64)
                (by simp [hrck32, leBytes32] : (rckb.drop 20 ++ leBytes32 recvCk.index).length = 16)]
              ir_sep_rw [reclaim_ptsTo (p := ab 0 + 1124#64) (n := 32) hrk1]
              have h376 : ab 0 + (OfNat.ofNat 372 + OfNat.ofNat 4) = ab 0 + 376#64 := by bv_omega
              have h408 : ab 0 + (OfNat.ofNat 372 + OfNat.ofNat 36) = ab 0 + 408#64 := by bv_omega
              have h440 : ab 0 + (408#64 + OfNat.ofNat 32) = ab 0 + 440#64 := by bv_omega
              simp only [BitVec.add_assoc, h376, h408, h440]
              refine IRReaches.conseq
                (Entails.trans (by dsimp only [newPub, newPriv, cl, List.Vector.toList]; sep_perm)
                  (AtomSep.sepConj_elim_right (ptsTo nextPtr dqTape (tape.take 32)) _))
                (nb38_blk52_to_24_ok m F K pops abortPre ab post
                  (ptsToUninit sretPtr 48 ∗ CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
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
                  hrk2 hrcs_le4 (by omega) (by omega) fun pa4 sa4 hpa4 hsa4 => ?_)
              rw [hrs1_eq]
              exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
                (hk24 pa4 sa4 (by omega) (by omega))
            · exfalso; revert hne; decide
        · exact ⟨rfl, rfl, rfl, rfl, ab0_off_ne_zero hab (off := 1124) (by omega), hrk1,
            ab0_off_bound hab (off := 1124) (len := 32) (by omega),
            by have h8 := ab0_align8 hab (off := 372) (by decide) (by omega); omega,
            ab0_off_bound hab (off := 372) (len := 72) (by omega), by omega, by omega⟩
      · exact ⟨rfl, hcl32, ab0_off_bound hab (off := 1220) (len := 32) (by omega)⟩
    · exact ⟨rfl, rfl, hcl32, ab0_off_bound hab (off := 964) (len := 32) (by omega),
        ab0_off_bound hab (off := 1220) (len := 32) (by omega)⟩
  · exact ⟨rfl, by decide, ab0_off_bound hab (off := 372) (len := 32) (by omega)⟩

/-! ## 4. Stage 3 & 4 (`Natural/Bug38` Site: `blk 24 -> 25 -> 35..38 -> (39) -> 40..43 -> 29`) -/

private theorem nb38_blk42_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    (msgTypeW : BitVec 32) (smPtr sretPtr statePtr : BitVec 64) (dqSm : Dfrac)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (mks : CryptoGames.LibsignalSession.MessageKeys) (pt : List (BitVec 8)) (pa5 sa5 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (haes : aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
      (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt)
    (hpa5 : pops.callPhys + mallocPhysCost sm.ciphertext.length ≤ pa5)
    (hsa5 : pops.callSlots + mallocSlotsCost sm.ciphertext.length ≤ sa5)
    (hret_ok : ∀ pa' sa',
      pa5 - (pops.callPhys + mallocPhysCost sm.ciphertext.length) ≤ pa' →
      sa5 - (pops.callSlots + mallocSlotsCost sm.ciphertext.length) ≤ sa' →
      (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full
          { applyTrProto { tr with ratchet := rs2, pqrState := tr.pqrState } sd1 with
            pendingPreKey := none, pendingKyberPreKey := none } ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        AesHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1348 ∗ Keep) ⊢ post []) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 42
      [.i64 smPtr, .i64 sretPtr, .i64 statePtr]
      (ptsToUninit sretPtr 48 ∗ ptsToU32 (ab 0) .full msgTypeW ∗ ptsToUninit (ab 0 + 4#64) 24 ∗
        RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
        RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
        IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 372#64) 544 ∗
        ptsToUninit (ab 0 + 916#64) 304 ∗
        ptsTo (ab 0 + 1220#64) .full (keyToBytes32 mks.cipherKey) ∗
        ptsTo (ab 0 + 1252#64) .full (keyToBytes32 mks.macKey) ∗
        ptsTo (ab 0 + 1284#64) .full (blockToBytesLE mks.iv) ∗
        ptsToU32 (ab 0 + 1300#64) .full mks.counter ∗ ptsToUninit (ab 0 + 1304#64) 44 ∗
        SessionStructureOwn m.Block statePtr .full sd1 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        AesHwStorageInv pl ∗ m.Heap pa5 sa5 ∗ Keep) := by
  ir_enter
  ir_open_inv (by unfold SignalMessageOwn; exact Entails.rfl :
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _) as ⟨smP7, hsm120', hsmP7⟩
  ir_open_inv (expose_box_slice_lt m.Block (smPtr + 0x18#64) dqSm sm.ciphertext)
    as ⟨ctPtr, hct63, hct_nz, hct_lt⟩
  ir_alloca_split (ab 0 + 916#64), [24, 280]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  ir_call (aes256CbcDecryptSpec pl m.Heap m.Block (ab 0 + 916#64) ctPtr (ab 0 + 1220#64)
      (ab 0 + 1284#64) dqSm .full .full sm.ciphertext (keyToBytes32 mks.cipherKey)
      (blockToBytesLE mks.iv) MAX_MALLOC_REQ pa5 sa5
      m.mallocStackNeed m.freeStackNeed pops.callStack)
  · ir_exists pa6; ir_exists sa6; ir_pure_left ⟨hpa6, hsa6⟩
    ir_sep_rw [repack_sm_after_aes m.Block smPtr ctPtr dqSm sm smAddrs smP7 hsm120' hsmP7]
    ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      reclaim_messageKeys_84_at (ab 0 + 1220#64) mks]
    ir_alloca_reclaim (ab 0 + 940#64), 408, [280, 84, 44]
    dsimp only [AesCbcDecResultOwn]; rw [haes]; dsimp only
    rw [AtomSep.sepExists_sepConj_left]; ir_exists outPtr; ir_pure_left ⟨hout_nz, hpt_lt⟩
    ir_steps; ir_branch_bv hneg1
    · exact False.elim (add_one_eq_zero_elim hct63 hneg1)
    · ir_enter
      ir_open_inv (aes_out_va_bound hpt_lt hct63) as hout_bnd
      ir_sep_rw [ptsToU64_pair_eq (ab 0 + 916#64) (BitVec.ofNat 64 sm.ciphertext.length) outPtr]
      ir_alloca_split (ab 0 + 292#64), [40, 16, 8, 16]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_steps
      rw [leBytes128_word128_exact
            (by simp [leBytes64] : (leBytes64 (BitVec.ofNat 64 sm.ciphertext.length) ++ leBytes64 outPtr).length = 16),
          ← ptsToU64_pair_eq (ab 0 + 332#64) (BitVec.ofNat 64 sm.ciphertext.length) outPtr]
      let tr' : TripleRatchet (List (BitVec 8)) := { tr with ratchet := rs2, pqrState := tr.pqrState }
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        (pack_tripleRatchet_parts m.Block (ab 0 + 28#64) tr rs2 tr.pqrState
          (ab0_off_bound hab (off := 28) (len := 264) (by omega)))]
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        (pack_rustVecU8_nonempty m.Block (ab 0 + 332#64) outPtr pt sm.ciphertext.length
          (ab0_off_bound hab (off := 332) (len := 24) (by omega)) hpt_lt hct63 hout_nz hout_bnd)]
      ir_alloca_reclaim (ab 0), 28, [4, 24]
      ir_alloca_reclaim (ab 0 + 356#64), 992, [16, 544, 16, 8, 408]
      ir_enter
      ir_open_inv (reloc_vecU8 m.Block .full pt (ab 0 + 332#64) (sretPtr + 8#64) (by bv_omega))
        as [pt24, hpt24]
      ir_open_inv (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_tripleRatchet m.Block .full tr'
        (ab 0 + 28#64) (ab 0 + 372#64) (ab0_off_bound hab (off := 372) (len := 264) (by omega)))
        as [tr264, htr264]
      ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        split_vec24_16_8 (ab 0 + 332#64) pt24 hpt24]
      ir_alloca_split sretPtr, [8, 16, 8, 16]
      ir_alloca_split (ab 0 + 292#64), [16, 8, 16]
      ir_alloca_split (ab 0 + 356#64), [16, 264, 712]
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
          ir_alloca_reclaim (ab 0), 1348, [28, 264, 16, 8, 16, 16, 8, 16, 264, 712]
          ir_sep_rw [pack_pollReady_ok m.Block sretPtr pt pt24 pad16 hsret48 hpt24 hpad16]
          ir_enter; ir_ret
          exact Entails.trans (by sep_perm) (hret_ok pa7 sa7 (by omega) (by omega))
        · exact ⟨rfl, rfl, by omega, by omega⟩
      · exact ⟨htr264, ab0_off_bound hab (off := 372) (len := 264) (by omega),
          ab0_off_bound hab (off := 28) (len := 264) (by omega)⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [keyToBytes32],
      by simp [blockToBytesLE], hct63, hsm_ct, hct_lt, by omega, by omega⟩

private theorem nb38_blk40_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (smPad : List (BitVec 8))
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (mkg : MessageKeyGenerator) (ms : MkgSplit mkg (ab 0 + 372#64))
    (spqrKey : Option (List (BitVec 8))) (salt : CryptoGames.HKDF.Salt)
    (pt : List (BitVec 8)) (pa3 sa3 : Nat)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsender_nz : senderPtr ≠ 0#64)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad : smPad.length = 7)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_addrs : smAddrs = sm.addresses) (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true)
    (hvm : pops.allowSignalMsgVerifyMac) (hmkg_seed_lt : mkg.seed.length < 2 ^ 61)
    (hsalt : recvKeyToSalt? spqrKey = some salt)
    (hmac :
      let mks := evalMkgGenerateKeys F (.seed mkg) salt
      let serAddrs := serializeProtocolAddresses uuidTryParse senderName senderDev32
        recipientName recipientDev32
      pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true)
    (haes :
      let mks := evalMkgGenerateKeys F (.seed mkg) salt
      aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
        (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt)
    (hpa3 : 2 * pops.callPhys + mallocPhysCost sm.ciphertext.length ≤ pa3)
    (hsa3 : 2 * pops.callSlots + mallocSlotsCost sm.ciphertext.length ≤ sa3)
    (hret_ok : ∀ pa' sa',
      pa3 - (2 * pops.callPhys + mallocPhysCost sm.ciphertext.length) ≤ pa' →
      sa3 - (2 * pops.callSlots + mallocSlotsCost sm.ciphertext.length) ≤ sa' →
      (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full
          { applyTrProto { tr with ratchet := rs2, pqrState := tr.pqrState } sd1 with
            pendingPreKey := none, pendingKyberPreKey := none } ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1348 ∗ Keep) ⊢ post []) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 40
      [.i64 ms.ptr, .i64 (BitVec.zeroExtend 64 1#32),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE ms.pad4 0)),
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
        ptsToUninit (ab 0 + 460#64) 232 ∗ ptsToUninit (ab 0 + 692#64) 36 ∗
        ptsToUninit (ab 0 + 728#64) 188 ∗ ptsToUninit (ab 0 + 916#64) 128 ∗
        ptsTo (ab 0 + 1044#64) .full ms.q0 ∗ ptsTo (ab 0 + 1060#64) .full ms.q1 ∗
        ptsTo (ab 0 + 1076#64) .full ms.q2 ∗ ptsTo (ab 0 + 1092#64) .full ms.q3 ∗
        ptsToUninit (ab 0 + 1108#64) 16 ∗
        OptVecU8Own m.Block (ab 0 + 1124#64) .full spqrKey ∗
        ptsToUninit (ab 0 + 1148#64) 72 ∗ ptsToUninit (ab 0 + 1220#64) 128 ∗
        (if ms.cap = 0 then emp else ptsTo ms.ptr .full mkg.seed ∗
          ptsToUninit (ms.ptr + BitVec.ofNat 64 mkg.seed.length) (ms.cap - mkg.seed.length) ∗
          m.Block ms.ptr ms.cap) ∗
        SessionStructureOwn m.Block statePtr .full sd1 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗ m.Heap pa3 sa3 ∗ Keep) := by
  ir_enter
  ir_alloca_split (ab 0 + 372#64), [4, 4, 16, 16, 16, 16, 16]
  ir_alloca_split (ab 0 + 1220#64), [84, 44]
  have _ := ms.hq0; have _ := ms.hq1; have _ := ms.hq2; have _ := ms.hq3
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd, zext64_trunc32]
  rw [leBytes128_word128_exact ms.hq0, leBytes128_word128_exact ms.hq1,
      leBytes128_word128_exact ms.hq2, leBytes128_word128_exact ms.hq3]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (pack_mkg_val_seed m.Block (ab 0 + 372#64) mkg ms
      (ab0_align8 hab (by decide) (by omega)) (ab0_off_bound hab (off := 372) (len := 88) (by omega)))]
  ir_alloca_reclaim (ab 0 + 1044#64), 80, [16, 16, 16, 16, 16]
  ir_call (mkgGenerateKeysSpec F m.Heap m.Block (ab 0 + 372#64) (ab 0 + 1124#64) (ab 0 + 1220#64)
      (.seed mkg) spqrKey salt pa3 sa3 pops.callStack)
  · ir_exists pa4; ir_exists sa4; ir_pure_left ⟨hpa4, hsa4⟩
    let mks := evalMkgGenerateKeys F (.seed mkg) salt
    dsimp only [MessageKeysAt]; ir_pure_left _
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_alloca_split (ab 0 + 372#64), [48, 40]
    ir_steps
    ir_sep_rw [smUnpacked_to_own m.Block smPtr dqSm sm smAddrs smPad hsm120 hsmPad]
    let serA := serializeProtocolAddresses uuidTryParse senderName senderDev32
      recipientName recipientDev32
    rcases td_addr_wit (block := m.Block) (senderPtr := senderPtr) (receiverPtr := receiverPtr)
      (dqS := dqS) (dqR := dqR) (sDev := senderDev32) (rDev := recipientDev32) (sm := sm)
      hsnd_sid hrcp_sid with ⟨hserA_ne, haddr_wit⟩
    ir_call (signalMessageVerifyMacSpec F m.Heap m.Block (ab 0 + 372#64) smPtr senderPtr
        receiverPtr (ab 0 + 260#64) (ab 0 + 228#64) (ab 0 + 1252#64) dqSm .full .full .full
        sm smAddrs
        (ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32)
        serA tr.remoteIdentityKey tr.localIdentityKey mks.macKey pa4 sa4
        pops.callPhys pops.callSlots pops.callStack pops.verifyMacEval)
    · ir_exists pa5; ir_exists sa5; ir_pure_left ⟨hpa5, hsa5⟩
      rw [hmac]; simp only [↓reduceIte, ResultNeg2AnyErrOwn]
      ir_exists macPad; ir_pure_left ⟨_, _, hmacPad⟩
      ir_steps; ir_branch_bv hne_mac
      · exfalso; revert hne_mac; decide
      · ir_enter; ir_steps; ir_branch_bv hbit0
        · exfalso; revert hbit0; decide
        · ir_alloca_reclaim (ab 0 + 4#64), 24, [8, 8, 8]
          ir_alloca_reclaim (ab 0 + 372#64), 544, [8, 1, 39, 40, 232, 36, 188]
          ir_alloca_reclaim (ab 0 + 916#64), 304, [128, 80, 24, 72]
          exact IRReaches.conseq (by sep_perm)
            (nb38_blk42_ok m F K pops abortPre ab post
              (ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
                ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
                SpqrOnceStorageInv pl ∗ Keep)
              hab (msgType32.truncate 32) smPtr sretPtr statePtr dqSm tr rs2 sd1 sm smAddrs mks pt pa5 sa5
              hsret48 hsm_ct haes (by omega) (by omega)
              fun pa' sa' hpa' hsa' =>
                Entails.trans (by dsimp only [CliHwStorageInv]; sep_perm)
                  (hret_ok pa' sa' (by omega) (by omega)))
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ab0_align8 hab (by decide) (by omega),
        ab0_off_bound hab (off := 372) (len := 48) (by omega),
        ab0_off_bound hab (off := 1252) (len := 32) (by omega),
        hsm_ser_lo, hsm_ser_hi, hsm_addrs,
        ⟨fun h => absurd h hsender_nz, fun h => absurd h hserA_ne⟩, by omega, by omega⟩
  · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 88) (by omega),
      ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 1124) (len := 24) (by omega),
      ab0_off_bound hab (off := 1220) (len := 84) (by omega),
      hsalt, (fun _ h => nomatch h),
      (fun _ h => by injection h with hg; subst hg; exact hmkg_seed_lt)⟩

private theorem nb38_blk37_to_40_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    (smPtr mkgPtr sretPtr statePtr : BitVec 64) (dqSm : Dfrac)
    (pad4 : List (BitVec 8)) (pqrState : List (BitVec 8)) (sm : SignalMessage)
    (smAddrs : Option (List (BitVec 8))) (smPad : List (BitVec 8))
    (spqrOut : Recv) (pa2 sa2 : Nat)
    (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0) (hsm24 : smPtr.toNat + 24 ≤ 2 ^ 64)
    (hsm_pqr : sm.pqRatchet.length ≤ 2097152) (hpqr_len : pqrState.length ≤ 300000)
    (hpqr_val : pops.trPqrValid pqrState)
    (hspqr_term : pops.spqrRecvTerminates pqrState sm.pqRatchet)
    (hrecv_ok : recv (spqrDeps F K) (spqrHkdfWith F) pqrState sm.pqRatchet = .ok spqrOut)
    (hpa2 : pops.spqrRecvPhys ≤ pa2) (hsa2 : pops.spqrRecvSlots ≤ sa2)
    (hk40 : ∀ pa3 sa3, pa2 - pops.spqrRecvPhys ≤ pa3 → sa2 - pops.spqrRecvSlots ≤ sa3 →
      IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 40
        [.i64 mkgPtr, .i64 (BitVec.zeroExtend 64 1#32),
         .i64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)),
         .i64 smPtr, .i64 sretPtr, .i64 statePtr]
        (RustVecU8Own m.Block (ab 0 + 204#64) .full pqrState ∗
          SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
          ptsToUninit (ab 0 + 728#64) 188 ∗ ptsToUninit (ab 0 + 1108#64) 16 ∗
          OptVecU8Own m.Block (ab 0 + 1124#64) .full spqrOut.key ∗
          ptsToUninit (ab 0 + 1148#64) 72 ∗ ptsToUninit (ab 0 + 1220#64) 128 ∗
          AesHwStorageInv pl ∗ SpqrOnceStorageInv pl ∗ m.Heap pa3 sa3 ∗ Keep)) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 37
      [.i64 smPtr, .i64 mkgPtr, .i64 (BitVec.zeroExtend 64 1#32),
       .i64 (BitVec.zeroExtend 64 (word32OfBytesLE pad4 0)), .i64 sretPtr, .i64 statePtr]
      (RustVecU8Own m.Block (ab 0 + 204#64) .full pqrState ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        ptsToUninit (ab 0 + 728#64) 188 ∗ ptsToUninit (ab 0 + 1108#64) 112 ∗
        ptsToUninit (ab 0 + 1220#64) 48 ∗ ptsToUninit (ab 0 + 1268#64) 80 ∗
        CliHwStorageInv pl ∗ m.Heap pa2 sa2 ∗ Keep) := by
  ir_enter; ir_steps
  dsimp only [CliHwStorageInv, SmUnpacked]
  ir_call (spqrRecvSpec F K pops.trPqrValid pops.spqrRecvTerminates m.Heap m.Block
      (ab 0 + 204#64) smPtr (ab 0 + 1220#64) .full dqSm pqrState sm.pqRatchet
      (SpqrOnceStorageInv pl) (SpqrOnceStorageInv pl) pa2 sa2
      pops.spqrRecvPhys pops.spqrRecvSlots pops.callStack)
  · ir_exists pa3; ir_exists sa3; ir_pure_left ⟨hpa3, hsa3⟩
    rw [hrecv_ok]; dsimp only [SpqrRecvResultOwn]; ir_pure_left _
    ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
        RustVecU8Own m.Block (ab 0 + 1220#64) .full spqrOut.state ⊢ _)
      as ⟨spqrCap, spqrPtr, _, hspqr_le, hspqr_63, hspqr_nz, hspqr_bnd⟩
    ir_steps; ir_branch_bv hneg1
    · exact False.elim (add_one_eq_zero_elim hspqr_63 hneg1)
    · simp only [BitVec.add_assoc]
      ir_enter
      ir_open_inv (reloc_optVecU8 m.Block spqrOut.key (ab 0 + 1244#64) (ab 0 + 1124#64)
        (ab0_off_bound hab (off := 1124) (len := 24) (by omega))) as ⟨pq24, hpq24⟩
      let lenBs := leBytes64 (BitVec.ofNat 64 spqrOut.state.length)
      let sp0 := lenBs ++ pq24.take 8
      let sp1 := pq24.drop 8
      have hsp0 : sp0.length = 16 := by simp [sp0, lenBs, leBytes64, hpq24]
      have hsp1 : sp1.length = 16 := by simp [sp1, hpq24]
      have h1236_sp : (ptsToU64 (ab 0 + 1236#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗
          ptsTo (ab 0 + 1244#64) .full pq24) =
          (ptsTo (ab 0 + 1236#64) .full sp0 ∗ ptsTo (ab 0 + 1252#64) .full sp1) := by
        dsimp only [ptsToU64, sp0, sp1, lenBs]
        rw [ptsTo_split2 (p := ab 0 + 1244#64) (bs := pq24) (n := 8) (by omega) (by omega),
            ← sepConj_assoc, ptsTo_join_step (by simp [leBytes64]) (by simp [leBytes64, hpq24])]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_sep_rw [h1236_sp]
      ir_alloca_split (ab 0 + 728#64), [12, 32, 144]
      ir_alloca_split (ab 0 + 1108#64), [16, 16, 8, 72]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_steps
      rw [leBytes128_word128_exact hsp0, leBytes128_word128_exact hsp1]
      have h740_resplit : (ptsTo (ab 0 + 740#64) .full sp0 ∗ ptsTo (ab 0 + 756#64) .full sp1) =
          (ptsTo (ab 0 + 740#64) .full lenBs ∗ ptsTo (ab 0 + 748#64) .full (pq24.take 16) ∗
            ptsToU64 (ab 0 + 764#64) .full (word64OfBytesLE (pq24.drop 16) 0)) := by
        dsimp only [ptsToU64]
        rw [leBytes64_word64_exact (by simp [hpq24]),
            ptsTo_join_step (by rw [hsp0]; bv_omega) (by simp [hsp0, hsp1]),
            show sp0 ++ sp1 = lenBs ++ pq24 by
              dsimp only [sp0, sp1]; rw [List.append_assoc, List.take_append_drop],
            ptsTo_append (by simp [lenBs, leBytes64, hpq24]),
            show lenBs.length = 8 by simp [lenBs, leBytes64],
            ptsTo_split2 (p := ab 0 + 740#64 + 8#64) (bs := pq24) (n := 16) (by omega) (by omega)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_sep_rw [h740_resplit]
      ir_steps
      rw [leBytes128_word128_exact (xs := pq24.take 16) (by simp [hpq24])]
      ir_branch_bv hspz
      all_goals
        ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
          (split_vec24_16_8 (ab 0 + 1124#64) pq24 hpq24).symm]
        ir_sep_rw [sepImp_mp (ptsTo (ab 0 + 1124#64) .full pq24)
          (OptVecU8Own m.Block (ab 0 + 1124#64) .full spqrOut.key)]
        ir_alloca_reclaim (ab 0 + 728#64), 188, [12, 8, 16, 8, 144]
        ir_alloca_reclaim (ab 0 + 1220#64), 128, [8, 8, 16, 16, 80]
      · have hc0 : spqrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hspz)
        simp only [hc0, ↓reduceIte, emp_sepConj]
        exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm) (hk40 pa3 sa3 hpa3 hsa3)
      · have hcnz : spqrCap ≠ 0 := by intro h0; subst h0; simp at hspz
        simp only [hcnz, ↓reduceIte]
        ir_enter
        ir_sep_rw [reclaim_vec_backing hspqr_le hspqr_bnd]
        ir_steps
        ir_call (freeBlockNoRefundSpec m.Heap m.Block spqrPtr spqrCap pa3 sa3 m.freeStackNeed)
        · ir_steps; exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm) (hk40 pa3 sa3 hpa3 hsa3)
  · exact ⟨rfl, rfl, rfl, ab0_off_ne_zero hab (off := 204) (by omega),
      ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 204) (len := 24) (by omega),
      hsm_nz, hsm_al, hsm24, ab0_off_ne_zero hab (off := 1220) (by omega),
      ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 1220) (len := 48) (by omega),
      hpqr_len, hpqr_val, hsm_pqr, by rw [hrecv_ok]; rfl, hspqr_term, hpa2, hsa2⟩

private theorem nb38_blk35_to_37_ok (Keep : SepProp)
    (fmtPtr smPtr sretPtr statePtr : BitVec 64)
    (mkg : MessageKeyGenerator) (pad4 tail52 fmtBytes : List (BitVec 8))
    (fmtCap pa2 sa2 : Nat)
    (hp4 : pad4.length = 4) (ht52 : tail52.length = 52)
    (hfmt_le : fmtBytes.length ≤ fmtCap) (hfmt_63 : fmtCap < 2 ^ 63)
    (hfmt_nz : fmtPtr ≠ 0#64) (hfmt_bnd : fmtPtr.toNat + fmtCap ≤ 2 ^ 64)
    (hk37 : ∀ (ms : MkgSplit mkg (ab 0 + 372#64)),
      IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 37
        [.i64 smPtr, .i64 ms.ptr, .i64 (BitVec.zeroExtend 64 1#32),
         .i64 (BitVec.zeroExtend 64 (word32OfBytesLE ms.pad4 0)), .i64 sretPtr, .i64 statePtr]
        (ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 ms.cap) ∗
          ptsToUninit (ab 0 + 372#64) 88 ∗ ptsToUninit (ab 0 + 916#64) 128 ∗
          ptsTo (ab 0 + 1044#64) .full ms.q0 ∗ ptsTo (ab 0 + 1060#64) .full ms.q1 ∗
          ptsTo (ab 0 + 1076#64) .full ms.q2 ∗ ptsTo (ab 0 + 1092#64) .full ms.q3 ∗
          ptsToUninit (ab 0 + 1108#64) 112 ∗ ptsToUninit (ab 0 + 1220#64) 48 ∗
          ptsToUninit (ab 0 + 1268#64) 80 ∗
          (if ms.cap = 0 then emp else ptsTo ms.ptr .full mkg.seed ∗
            ptsToUninit (ms.ptr + BitVec.ofNat 64 mkg.seed.length) (ms.cap - mkg.seed.length) ∗
            m.Block ms.ptr ms.cap) ∗
          m.Heap pa2 sa2 ∗ Keep)) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 35
      [.i64 (BitVec.ofNat 64 fmtCap), .i64 smPtr, .i64 fmtPtr,
       .i64 (BitVec.zeroExtend 64 1#32), .i64 sretPtr, .i64 statePtr]
      (ptsToUninit (ab 0 + 12#64) 8 ∗
        ptsToU32 (ab 0 + 372#64) .full 1#32 ∗ ptsTo (ab 0 + 376#64) .full pad4 ∗
        RustVecU8Own m.Block (ab 0 + 380#64) .full mkg.seed ∗
        ptsToU32 (ab 0 + 404#64) .full mkg.counter ∗ ptsTo (ab 0 + 408#64) .full tail52 ∗
        ptsToU64 (ab 0 + 916#64) .full (BitVec.ofNat 64 fmtCap) ∗
        ptsToU64 (ab 0 + 924#64) .full fmtPtr ∗
        ptsToU64 (ab 0 + 932#64) .full (BitVec.ofNat 64 fmtBytes.length) ∗
        ptsTo fmtPtr .full fmtBytes ∗
        (if fmtCap = 0 then emp else
          ptsToUninit (fmtPtr + BitVec.ofNat 64 fmtBytes.length) (fmtCap - fmtBytes.length) ∗
          m.Block fmtPtr fmtCap) ∗
        ptsToUninit (ab 0 + 940#64) 408 ∗ m.Heap pa2 sa2 ∗ Keep) := by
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
  ir_alloca_split (ab 0 + 940#64), [104, 32, 32, 112, 32, 96]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [leBytes128_word128_exact hq0, leBytes128_word128_exact hq1,
      leBytes128_word128_exact hq2, leBytes128_word128_exact hq3]
  ir_branch_bv hfmtz
  all_goals
    ir_alloca_reclaim (ab 0 + 372#64), 88, [4, 4, 8, 8, 16, 16, 16, 16]
    ir_alloca_reclaim (ab 0 + 916#64), 128, [8, 8, 8, 104]
    ir_alloca_reclaim (ab 0 + 1220#64), 128, [16, 16, 96]
    ir_alloca_split (ab 0 + 1220#64), [48, 80]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · have hc0 : fmtCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hfmtz)
    subst hc0
    rw [List.eq_nil_of_length_eq_zero (show fmtBytes.length = 0 by omega), ptsTo_nil]
    simp only [↓reduceIte, emp_sepConj]
    exact IRReaches.conseq (by dsimp only [ms]; sep_perm) (hk37 ms)
  · have hcnz : fmtCap ≠ 0 := by intro h0; subst h0; simp at hfmtz
    simp only [hcnz, ↓reduceIte]
    ir_enter
    ir_sep_rw [reclaim_vec_backing hfmt_le hfmt_bnd]
    ir_steps
    ir_call (freeBlockNoRefundSpec m.Heap m.Block fmtPtr fmtCap pa2 sa2 m.freeStackNeed)
    · ir_steps; exact IRReaches.conseq (by dsimp only [ms]; sep_perm) (hk37 ms)

private theorem nb38_blk24_ok (Keep : SepProp)
    (hab : AllocaBaseBoundsMod16Ok natBug38TryDecryptIR.allocas
      natBug38TryDecryptHints.layout.allocaOffs ab)
    (hvt115 : pl.atomAddr
        CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_115AtomId =
      pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id)
    (msgType32 smPtr sretPtr statePtr receiverPtr senderPtr : BitVec 64)
    (dqS dqR dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (ck : ChainKey)
    (sd1 : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (smPad : List (BitVec 8)) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (mkg : MessageKeyGenerator) (rs2 : RatchetState) (spqrOut : Recv)
    (salt : CryptoGames.HKDF.Salt) (pt : List (BitVec 8)) (pa sa : Nat)
    (hmt : msgType32.truncate 8 = messageTypeByte msgType)
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsender_nz : senderPtr ≠ 0#64)
    (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0)
    (hsm120 : smPtr.toNat + 120 ≤ 2 ^ 64) (hsmPad : smPad.length = 7)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58)
    (hsm_addrs : smAddrs = sm.addresses) (hsm_pqr : sm.pqRatchet.length ≤ 2097152)
    (hsm_ct : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsnd_sid : (serviceIdParse uuidTryParse senderName).isSome = true)
    (hrcp_sid : (serviceIdParse uuidTryParse recipientName).isSome = true)
    (hch_ok : ChainsOk tr.ratchet) (hmfj : tr.ratchet.maxForwardJumps ≤ 25000)
    (hpqr_len : tr.pqrState.length ≤ 300000) (hpqr_val : pops.trPqrValid tr.pqrState)
    (hspqr_term : pops.spqrRecvTerminates tr.pqrState sm.pqRatchet)
    (hvm : pops.allowSignalMsgVerifyMac) (hcmk_allow : pops.allowConsumeMk)
    (hcmk_dom : pops.consumeMkDom sm.senderRatchetKey ck sm.counter msgType tr.ratchet)
    (hseed_lt : ∀ rc ∈ tr.ratchet.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hcmk_ok : pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet = (.ok mkg, rs2))
    (hrecv_ok : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hmac :
      let mks := evalMkgGenerateKeys F (.seed mkg) salt
      let serAddrs := serializeProtocolAddresses uuidTryParse senderName senderDev32
        recipientName recipientDev32
      pops.verifyMacEval F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true)
    (haes :
      let mks := evalMkgGenerateKeys F (.seed mkg) salt
      aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
        (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt)
    (hpa : pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys +
      mallocPhysCost sm.ciphertext.length ≤ pa)
    (hsa : pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots +
      mallocSlotsCost sm.ciphertext.length ≤ sa)
    (hret_ok : ∀ pa' sa',
      pa - (pops.consumeMkPhys + pops.spqrRecvPhys + 3 * pops.callPhys +
        mallocPhysCost sm.ciphertext.length) ≤ pa' →
      sa - (pops.consumeMkSlots + pops.spqrRecvSlots + 3 * pops.callSlots +
        mallocSlotsCost sm.ciphertext.length) ≤ sa' →
      (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
        SessionStructureOwn m.Block statePtr .full
          { applyTrProto { tr with ratchet := rs2, pqrState := tr.pqrState } sd1 with
            pendingPreKey := none, pendingKyberPreKey := none } ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1348 ∗ Keep) ⊢ post []) :
    IRReaches natBug38TryDecryptIR (nb38Callees m F K pops abortPre) ab post 24
      [.i64 (BitVec.zeroExtend 64 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)),
       .i64 smPtr, .i64 msgType32, .i64 sretPtr, .i64 statePtr]
      (ptsToUninit sretPtr 48 ∗ ptsToUninit (ab 0) 4 ∗
        ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗ ptsToU32 (ab 0 + 12#64) .full sm.counter ∗
        ptsToUninit (ab 0 + 16#64) 4 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗ ptsToUninit (ab 0 + 292#64) 368 ∗
        ptsTo (ab 0 + 660#64) .full ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index) ∗
        ptsTo (ab 0 + 676#64) .full ((keyToBytes32 ck.key).take 16) ∗
        ptsToUninit (ab 0 + 692#64) 656 ∗ SessionStructureOwn m.Block statePtr .full sd1 ∗
        ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
        ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
        SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗
        CliHwStorageInv pl ∗ m.Heap pa sa ∗ Keep) := by
  have _hsym37 : (nb38Callees m F K pops abortPre).symAddr 37 =
      pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id := by
    rw [← hvt115]; exact BitVec.add_zero _
  have hckb32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  ir_enter
  ir_alloca_split (ab 0 + 692#64), [16, 4, 16, 188, 8, 8, 8, 24, 8, 8, 8, 360]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps
  simp only [BitVec.add_assoc, _hsym37, zext64_trunc32]
  repeat rw [leBytes128_word128_exact (by simp [hckb32, leBytes32])]
  rw [show BitVec.zeroExtend 64 ((0x20#32 &&& 0xffff#32) ||| 0x60000000#32) = 0x60000020#64 from rfl,
      show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
  ir_sep_rw [by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (pack_ck36_16_4_16 (ab 0 + 692#64) ck (ab0_off_bound hab (off := 692) (len := 36) (by omega)))]
  ir_call (protocolAddressFmtSpec pl m.Heap m.Block senderPtr (ab 0 + 964#64) (ab 0 + 916#64)
      (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id)
      dqS senderName senderDev32 pa sa pops.callPhys pops.callSlots pops.callStack) with rfmt
  · ir_exists pa1; ir_exists sa1; ir_exists fmtBytes; ir_pure_left ⟨hfmt0, hpa1, hsa1⟩
    ir_steps; ir_branch_bv hnz_fmt
    · exfalso; exact absurd hfmt0 (by simpa using hnz_fmt)
    · ir_sep_rw [reclaim_ptsTo (p := ab 0 + 660#64)
        (by simp [hckb32, leBytes32] : ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index).length = 16)]
      ir_sep_rw [reclaim_ptsTo (p := ab 0 + 676#64)
        (by simp [hckb32] : ((keyToBytes32 ck.key).take 16).length = 16)]
      ir_alloca_reclaim (ab 0 + 660#64), 32, [16, 16]
      ir_alloca_reclaim (ab 0 + 940#64), 408, [24, 24, 360]
      ir_enter
      ir_open_inv (by unfold RustVecU8Own; exact Entails.rfl :
          RustVecU8Own m.Block (ab 0 + 916#64) .full fmtBytes ⊢ _)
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
           (if (pops.consumeMkEval F sm.senderRatchetKey ck sm.counter msgType tr.ratchet).1 =
               .error .panic then abortPre else emp)) := by
        rw [hcmk_ok]; simp [sepConj_emp]
      ir_sep_rw [habort_eq]
      ir_call (ratchetConsumeMessageKeySpec F m.Heap m.Block abortPre (ab 0 + 372#64) (ab 0 + 28#64)
          (smPtr + 0x38#64) (ab 0 + 692#64) fmtPtr dqSm .full .full tr.ratchet sm.senderRatchetKey
          ck sm.counter msgType fmtBytes pa1 sa1 pops.consumeMkPhys pops.consumeMkSlots
          pops.callStack pops.consumeMkEval pops.consumeMkDom)
      · simp only [hcmk_ok, reduceCtorEq, ↓reduceIte, Except.map]
        ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
        dsimp only [ConsumeMessageKeyResultOwn, LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.MessageKeyGenValOwn]
        ir_exists pad4; ir_exists tail52; ir_pure_left ⟨_, _, hp4, ht52⟩
        have hmkg_seed_lt : mkg.seed.length < 2 ^ 61 :=
          pops.consumeMk_seed_len_lt F _ _ _ _ hseed_lt hcmk_ok
        ir_steps; ir_branch_bv hne2
        · simp only [BitVec.add_assoc, BitVec.reduceAdd]
          ir_alloca_reclaim (ab 0 + 12#64), 8, [4, 4]
          exact IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
            (nb38_blk35_to_37_ok m F K pops abortPre ab post
              (ptsToUninit sretPtr 48 ∗ ptsToU32 (ab 0) .full (msgType32.truncate 32) ∗
                ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
                ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
                RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
                RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
                IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
                IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
                ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 460#64) 232 ∗
                ptsToUninit (ab 0 + 692#64) 36 ∗ ptsToUninit (ab 0 + 728#64) 188 ∗
                SessionStructureOwn m.Block statePtr .full sd1 ∗
                ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
                ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
                SmUnpacked m.Block smPtr dqSm sm smAddrs smPad ∗ CliHwStorageInv pl ∗ Keep)
              fmtPtr smPtr sretPtr statePtr mkg pad4 tail52 fmtBytes fmtCap pa2 sa2
              hp4 ht52 hfmt_le hfmt_63 hfmt_nz hfmt_bnd fun ms =>
                IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
                  (nb38_blk37_to_40_ok m F K pops abortPre ab post
                    (ptsToUninit sretPtr 48 ∗ ptsToU32 (ab 0) .full (msgType32.truncate 32) ∗
                      ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
                      ptsToU64 (ab 0 + 12#64) .full (BitVec.ofNat 64 ms.cap) ∗
                      ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
                      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
                      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
                      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
                      ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToUninit (ab 0 + 372#64) 88 ∗
                      ptsToUninit (ab 0 + 460#64) 232 ∗ ptsToUninit (ab 0 + 692#64) 36 ∗
                      ptsToUninit (ab 0 + 916#64) 128 ∗
                      ptsTo (ab 0 + 1044#64) .full ms.q0 ∗ ptsTo (ab 0 + 1060#64) .full ms.q1 ∗
                      ptsTo (ab 0 + 1076#64) .full ms.q2 ∗ ptsTo (ab 0 + 1092#64) .full ms.q3 ∗
                      (if ms.cap = 0 then emp else ptsTo ms.ptr .full mkg.seed ∗
                        ptsToUninit (ms.ptr + BitVec.ofNat 64 mkg.seed.length) (ms.cap - mkg.seed.length) ∗
                        m.Block ms.ptr ms.cap) ∗
                      SessionStructureOwn m.Block statePtr .full sd1 ∗
                      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
                      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗ Keep)
                    hab smPtr ms.ptr sretPtr statePtr dqSm ms.pad4 tr.pqrState sm smAddrs smPad
                    spqrOut pa2 sa2 hsm_nz hsm_al (by omega) hsm_pqr hpqr_len hpqr_val hspqr_term
                    hrecv_ok (by omega) (by omega) fun pa3 sa3 hpa3 hsa3 =>
                      IRReaches.conseq (by sep_perm)
                        (nb38_blk40_ok m F K pops abortPre ab post Keep hab msgType32 smPtr sretPtr
                          statePtr receiverPtr senderPtr dqS dqR dqSm tr rs2 sd1 sm smAddrs smPad
                          senderName senderDev32 recipientName recipientDev32 mkg ms spqrOut.key salt pt
                          pa3 sa3 hsret48 hsender_nz hsm120 hsmPad hsm_ser_lo hsm_ser_hi hsm_addrs hsm_ct
                          hsnd_sid hrcp_sid hvm hmkg_seed_lt hsalt hmac haes (by omega) (by omega)
                          (fun pa' sa' hpa' hsa' => hret_ok pa' sa' (by omega) (by omega)))))
        · exfalso; revert hne2; decide
      · exact ⟨rfl, rfl, rfl, rfl, by simp, by rw [zext64_trunc32_trunc8]; exact hmt,
          rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 372) (len := 88) (by omega),
          by omega, by omega, rfl, hch_ok, hmfj, hcmk_dom, by omega, by omega⟩
  · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 964) (len := 24) (by omega),
      ab0_align8 hab (by decide) (by omega), ab0_off_bound hab (off := 916) (len := 24) (by omega),
      Or.inr rfl, serviceIdParse_length_le_1048576 hsnd_sid, by omega, by omega⟩

end StageHelpers

/-! ## 6. Full `IRFnOk` Assembly & Headline `AbiCallOk` Theorems -/

private theorem nb38_ir_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp)
    (hvt115 : pl.atomAddr
        CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_115AtomId =
      pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id)
    (hpred : ∀ sd sm mt sN sD rN rD tp,
      pops.tryDecryptPred sd sm mt sN sD rN rD tp →
      natBug38TryDecryptPred F K pops sd sm mt sN sD rN rD tp)
    (hno_exc : pops.allowSampleNttExcuse = false)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = false := by rfl) :
    VDec.IR.IRFnOkAllocaBoundsMod16 natBug38TryDecryptHints.layout.allocaOffs
      natBug38TryDecryptIR (nb38Callees m F K pops abortPre)
      (abiCallSpec 7 0
        (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
          smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
          senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)) := by
  intro ab args hab
  rw [nb38_allocas_eq]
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
      hsm_nz, hsm_al, hsm_addrs, hbd, htdp, hpa_tot, hsa_tot⟩
    rw [rx0] at h0; rw [rx1] at h1; rw [rx2] at h2; rw [rx3] at h3
    rw [rx4] at h4; rw [rx5] at h5; rw [rx6] at h6
    clear rx0 rx1 rx2 rx3 rx4 rx5 rx6
    subst v0; subst v1; subst v2; subst v3; subst v4; subst v6
    rcases hbd with
      ⟨hlik_len, hrik_len, _, hsnd_sid, hrcp_sid, hsm_ser_lo, hsm_ser_hi, hsm_pqr, hsm_ct, htr_all⟩
    rcases hpred _ _ _ _ _ _ _ _ htdp with
      ⟨hmt_pk, ⟨localIk, hlik⟩, hrem_ne, ⟨remoteIk, hrik⟩,
       tr, oldSc, rk1, recvCk, rs1, mkg, rs2, spqrOut, salt, pt,
       htr, hfind, hrcs_le4, hsc, hcc1, hdh_some, hcmk_ok, hrecv_ok, hsalt, hmac0, haes⟩
    rw [← serAddrs_trunc8_eq] at hmac0
    have hres_ok : evalTryDecryptWithState F K pops sd sm msgType
        senderName senderDev32 recipientName recipientDev32 tape =
        .ok (pt, { applyTrProto { tr with ratchet := rs2, pqrState := tr.pqrState }
          (pops.trSessionAfter sd) with pendingPreKey := none, pendingKyberPreKey := none }) := by
      unfold evalTryDecryptWithState; dsimp only
      rw [htr]; dsimp only; rw [hfind]; dsimp only; rw [hdh_some]; dsimp only
      simp only [hcmk_ok]; rw [hrecv_ok]; dsimp only; rw [hsalt]; dsimp only
      rw [hmac0, hcommit]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, haes]
    have hpan_f : (evalTryDecryptWithState F K pops sd sm msgType
        senderName senderDev32 recipientName recipientDev32 tape).isPanic = false := by
      rw [hres_ok]; rfl
    rw [hpan_f]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
    ir_open_inv (by unfold SignalMessageOwn; exact Entails.rfl :
        SignalMessageOwn m.Block smPtr dqSm sm smAddrs ⊢ _) as ⟨smPad, hsm120, hsmPad⟩
    let tailP : List VDec.IR.Val → SepProp := fun retVals =>
      abiCallPost
        (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr
          receiverPtr smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
          senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)
        [.i64 sretPtr, .i64 statePtr, .i64 senderPtr, .i64 receiverPtr, .i64 smPtr,
         .i64 v5, .i64 sessType] 0 retVals ∗
      ptsToUninit (ab 0) 1348
    refine IRReaches.change_tailPost_of_noTailCall (tailPost1 := tailP) (by decide +kernel) ?_
    refine IRReaches.conseq (by sep_perm)
      (nb38_blk0_to_8_ok m F K pops abortPre ab tailP _ hab sretPtr statePtr senderPtr receiverPtr
        smPtr v5 sessType dqS dqR sd localIk remoteIk senderName senderDev32 recipientName
        recipientDev32 hlik_len hrik_len hlik hrem_ne hrik fun selfW hself => ?_)
    have hrc_ex : (∃ tr', pops.trExtract sd (evalIsSelfSend sd recipientName senderName) = .ok tr') →
        ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain :=
      fun ⟨tr', htr'⟩ => (htr_all _ tr' htr').1
    have hmt_zext : (BitVec.zeroExtend 64 (v5.truncate 32)).truncate 8 = messageTypeByte msgType := by
      rw [zext64_trunc32_trunc8]; exact h5
    refine IRReaches.conseq (by dsimp only [SmUnpacked]; sep_perm)
      (nb38_blk8_to_45_ok m F K pops abortPre ab tailP _ hab statePtr selfW sretPtr smPtr
        (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr
        (BitVec.zeroExtend 64 (v5.truncate 32)) senderPtr dqSm sd
        (evalIsSelfSend sd recipientName senderName) tr oldSc rk1 recvCk sm smAddrs smPad
        physAvail slotsAvail hself htr hfind hsc hcc1
        (by clear * - hpa_tot; unfold tryDecryptPhysCost at hpa_tot; omega)
        (by clear * - hsa_tot; unfold tryDecryptSlotsCost at hsa_tot; omega) hrc_ex
        fun pa2 sa2 hpa2 hsa2 => ?_)
    rcases htr_all _ tr htr with
      ⟨_, _, hmfj, hdh_ok, hpqr_len, hpqr_val, _, hseed_lt, htape32_fn, hspqr_term_ok,
       hvm, _, hcmk_allow, _, hcmk_dh⟩
    have htape32 : 32 ≤ tape.length := htape32_fn hfind
    have hspqr_term : pops.spqrRecvTerminates tr.pqrState sm.pqRatchet := by
      rcases hspqr_term_ok with he | ht
      · rw [hno_exc] at he; cases he
      · exact ht
    refine IRReaches.conseq (by sep_perm)
      (nb38_blk45_to_24_ok m F K pops abortPre ab tailP _ hab
        (BitVec.zeroExtend 64 (v5.truncate 32)) smPtr sretPtr statePtr receiverPtr senderPtr nextPtr
        dqSm dqTape tr oldSc rk1 recvCk rs1 sm smAddrs smPad tape pa2 sa2 hsc hcc1 hdh_some
        htape32 hrcs_le4
        (by clear * - hpa_tot hpa2; unfold tryDecryptPhysCost at hpa_tot; omega)
        (by clear * - hsa_tot hsa2; unfold tryDecryptSlotsCost at hsa_tot; omega) hevict
        fun pa3 sa3 hpa3 hsa3 => ?_)
    have hch_ok' : ChainsOk rs1 := hdh_ok rs1 recvCk hdh_some
    have hseed_lt' : ∀ rc ∈ rs1.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61 :=
      dhRatchetStep_seed_len_lt hseed_lt hdh_some
    have hmfj' : rs1.maxForwardJumps ≤ 25000 := by
      have hmfj0 := hmfj rfl
      unfold evalDhRatchetStep at hdh_some
      rw [hsc] at hdh_some; dsimp only at hdh_some; rw [hcc1] at hdh_some; dsimp only at hdh_some
      have h32 : (tape.take 32).length = 32 := by simp [htape32]
      simp only [h32, ↓reduceDIte] at hdh_some
      cases hc2 : pops.createChainEval rk1 sm.senderRatchetKey ⟨clampScalar ⟨tape.take 32, h32⟩⟩ with
      | error _ => rw [hc2] at hdh_some; cases hdh_some
      | ok p2 =>
        rcases p2 with ⟨rk2, sck⟩
        simp only [hc2, Option.some.injEq, Prod.mk.injEq] at hdh_some
        rw [← hdh_some.1]; exact hmfj0
    have htail_ret : ∀ pa' sa',
        physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa' →
        slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa' →
        (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
          SessionStructureOwn m.Block statePtr .full
            { applyTrProto { tr with ratchet := rs2, pqrState := tr.pqrState }
              (pops.trSessionAfter sd) with
              pendingPreKey := none, pendingKyberPreKey := none } ∗
          m.Heap pa' sa' ∗ ptsToUninit (ab 0) 1348 ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
          SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
          CliHwStorageInv pl ∗
          CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32)) ⊢ tailP [] := by
      intro pa' sa' hpa_f hsa_f
      dsimp only [tailP, abiCallPost, tryDecryptWithStateSpec]
      rw [hres_ok]; dsimp only
      refine Entails.trans (by sep_perm : _ ⊢
        (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗
          SessionStructureOwn m.Block statePtr .full
            { applyTrProto { tr with ratchet := rs2, pqrState := tr.pqrState }
              (pops.trSessionAfter sd) with
              pendingPreKey := none, pendingKyberPreKey := none } ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
          SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
          CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32) ∗
          CliHwStorageInv pl ∗ m.Heap pa' sa') ∗ ptsToUninit (ab 0) 1348)
        (sepConj_mono_left _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ pa')
      refine Entails.trans ?_ (sepExists_intro _ sa')
      refine Entails.trans ?_ (sepExists_intro _ (nextPtr + 32#64))
      refine Entails.trans ?_ (sepExists_intro _ (tape.drop 32))
      rw [pure_eq_emp ⟨hpa_f, hsa_f⟩, emp_sepConj]
      exact Entails.rfl
    rw [zext64_trunc32]
    exact IRReaches.conseq (by sep_perm)
      (nb38_blk24_ok m F K pops abortPre ab tailP
        (CoinsState pl dqTape (nextPtr + 32#64) (tape.drop 32))
        hab hvt115 (BitVec.zeroExtend 64 (v5.truncate 32)) smPtr sretPtr statePtr receiverPtr senderPtr
        dqS dqR dqSm { tr with ratchet := rs1 } recvCk (pops.trSessionAfter sd)
        sm smAddrs smPad msgType senderName senderDev32 recipientName recipientDev32
        mkg rs2 spqrOut salt pt pa3 sa3 hmt_zext hsret48 hsend_nz hsm_nz hsm_al hsm120 hsmPad
        hsm_ser_lo hsm_ser_hi hsm_addrs hsm_pqr hsm_ct hsnd_sid hrcp_sid hch_ok' hmfj'
        hpqr_len hpqr_val hspqr_term hvm hcmk_allow (hcmk_dh hfind rs1 recvCk msgType hdh_some)
        hseed_lt' hcmk_ok hrecv_ok hsalt hmac0 haes
        (by clear * - hpa_tot hpa2 hpa3; unfold tryDecryptPhysCost at hpa_tot; omega)
        (by clear * - hsa_tot hsa2 hsa3; unfold tryDecryptSlotsCost at hsa_tot; omega)
        (fun pa' sa' hpa' hsa' => Entails.trans (by sep_perm) (htail_ret pa' sa'
          (by clear * - hpa_tot hpa2 hpa3 hpa'; unfold tryDecryptPhysCost at hpa_tot ⊢; omega)
          (by clear * - hsa_tot hsa2 hsa3 hsa'; unfold tryDecryptSlotsCost at hsa_tot ⊢; omega))))

public section

/-- Headline `AbiCallOk` contract for `Natural/Bug38`'s mutated
`libsignal_cli_handshake::try_decrypt_with_state<Coins>`, using only the 3-atom
`NatBug38TryDecryptLoadedCtx` under `natBug38TryDecryptPred`. -/
theorem natBug38_try_decrypt_with_state_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) (hpl : CliHrmPlacement pl)
    (hctx : ctx ⊢ NatBug38TryDecryptLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hfmt_ok : ProtocolAddrFmtOk onExit pl ctx m pops)
    (hvt115 : pl.atomAddr
        CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_115AtomId =
      pl.atomAddr LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_115Atom.id)
    (hpred : ∀ sd sm mt sN sD rN rD tp,
      pops.tryDecryptPred sd sm mt sN sD rN rD tp →
      natBug38TryDecryptPred F K pops sd sm mt sN sD rN rD tp)
    (hno_exc : pops.allowSampleNttExcuse = false)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac) (sd : ProtoSessionData) (sm : SignalMessage)
    (smAddrs : Option (List (BitVec 8))) (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = false := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr natBug38TryDecryptAtom.id) ctx
      (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
        smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
        senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail) :=
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    natBug38TryDecryptAtom natBug38TryDecryptMachCFG natBug38TryDecryptHints natBug38TryDecryptIR
    (nb38Callees m F K pops abortPre)
    (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
      smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType
      senderName senderDev32 recipientName recipientDev32 tape physAvail slotsAvail)
    7 0 (nb38Mcs m pops)
    (nb38_ctx_code hctx) natBug38TryDecrypt_decompiled natBug38TryDecrypt_all64
    rfl rfl rfl
    (by dsimp [tryDecryptWithStateSpec, tryDecryptStackNeed, nb38Mcs, tdMcsBase,
          natBug38TryDecryptHints]; omega)
    {}
    (nb38_callees_ok m F K pops abortPre hpl hctx hrt hm pext hfmt_ok hmlkem)
    (nb38_ir_ok m F K pops abortPre hvt115 hpred hno_exc sretPtr statePtr senderPtr receiverPtr
      smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType senderName senderDev32
      recipientName recipientDev32 tape physAvail slotsAvail hevict hcommit)
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _
      (by dsimp [nb38Mcs, tdMcsBase]; omega))

/-- Vacuous `.whisper` discharge for the mutated `libsignal_cli_ratchet::try_decrypt_with_state`
monomorphization: `natBug38TryDecryptPred` restricts `msgType = .preKey`, so any `.whisper`
precondition is immediately contradictory. -/
theorem natBug38_ratchet_try_decrypt_vacuous {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (addr : BitVec 64)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp)
    (hpred : ∀ sd sm mt sN sD rN rD tp,
      pops.tryDecryptPred sd sm mt sN sD rN rD tp →
      natBug38TryDecryptPred F K pops sd sm mt sN sD rN rD tp)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac) (sd : ProtoSessionData) (sm : SignalMessage)
    (smAddrs : Option (List (BitVec 8))) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit addr ctx
      (LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.tryDecryptWithStateSpec m F K pops abortPre
        sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape
        sd sm smAddrs .whisper sessType senderName senderDev32 recipientName recipientDev32
        tape physAvail slotsAvail) := by
  intro rb cap _ _
  dsimp only [LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0.tryDecryptWithStateSpec]
  have hpull : ∀ (A B C D : SepProp) (P : Prop),
      (A ∗ B ∗ C ∗ ⌜P⌝ ∗ D) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ D) := fun _ _ _ _ _ => by sep_perm
  refine Reaches.mono_pre (hpull _ _ _ _ _) (Reaches.pure_left fun h => ?_)
  have hpk := (hpred _ _ _ _ _ _ _ _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1
  cases hpk

end

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug38TryDecrypt
