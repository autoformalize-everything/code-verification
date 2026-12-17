/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib
public import ProofLib.VDec.V2
public import ProofLib.IPM
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.AllocShims
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs
public import LibsignalBinary.Proofs.Spqr.Gf16Accel
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Cli.Coins
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.StoresDrop1
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HandshakeClone0
public import LibsignalBinary.Proofs.Cli.HandshakeDrops2
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1
public import GeneratedLean.VDec.CliHandshakeTryDecryptDecomp
import LibsignalBinary.Proofs.Cli.SpqrNoInvalidParams
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv

/-!
# MAC-Failure `try_decrypt_with_state<Coins>` V2 Helper Blocks (`WeakStateTryDecryptErr1`)

VDec V2 infrastructure, epilogue blocks returning `MacFailSpeOwn`
(`tag = 24 ≠ 23`), and Stages 1–2a of `try_decrypt_with_state<Coins>`
(`tryDecryptWithStateAtom`) for the `Historical/WeakState` first-attempt
MAC-failure path.
-/

set_option autoImplicit false

@[expose] public section

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (keyToBytes32_bytesToKey32)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey PrivateKey IdentityKey ChainKey SenderChain ReceiverChain
  RatchetState TripleRatchet SignalMessage MessageType MessageKeyGenerator
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (MlKem Recv spqrDeps spqrHkdfWith recv recvKeyToSalt?)
open LibsignalBinary.Generated.Cli (
  lanon_f338034f43cf1bed19add95adef97012_5Atom lanon_f338034f43cf1bed19add95adef97012_5AtomId
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Cli.Coins
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (protocolAddressFmtSpec)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  tryDecryptWithStateAtom handshakeDropGlueChainAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  ofNat64_toNat ofNat64_eq_zero_iff RelocAt reloc_ptsTo reloc_pair reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.HandshakeDrops2 (
  dropGlueChainSpec handshake_drop_glue_chain_of_code
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  evalIsSelfSend evalDhRatchetStep tryDecryptPhysCost tryDecryptSlotsCost
  tryDecryptStackNeed TryDecryptWithStateBounded
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (
  TryDecryptLoadedCtx td_ctx_drop_chain td_ctx_coins td_ctx_rodata5
  td_memcpy_uninit_ok leBytes64_word64_exact leBytes128_word128_exact
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (ProtocolAddrFmtOk)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok allocasUninit)
open VDec.Lift (FrameLayout)
open GeneratedLean.VDec.CliHandshakeTryDecryptDecomp

/-! ## 0. `MacFailSpeOwn` & `TryDecryptMacFailPath` Spec -/

/-- Exact ownership of the tag-24 (`InvalidMessage`) string error returned by
`try_decrypt_with_state` when `verifyMac` fails (`tag = 24 ≠ 23 DuplicatedMessage`). -/
def MacFailSpeOwn (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64) : SepProp :=
  ∃ₛ (strBs tail16 : List (BitVec 8)),
    SignalProtocolErrorValOwn block sretPtr .full (.withString 24 strBs tail16)

/-- Straight-line pure witness predicate characterizing the `Historical/WeakState`
first-attempt MAC-failure path through `try_decrypt_with_state`. -/
def TryDecryptMacFailPath (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) : Prop :=
  ∃ (localIk remoteIk : IdentityKey) (tr : TripleRatchet (List (BitVec 8)))
    (oldSc : SenderChain) (rk1 : List (BitVec 8)) (recvCk : ChainKey)
    (h32 : (tape.take 32).length = 32)
    (rk2 : List (BitVec 8)) (sendCk : ChainKey)
    (rs' : RatchetState) (mkg : MessageKeyGenerator) (rs2 : RatchetState)
    (spqrOut : Recv) (salt : CryptoGames.HKDF.Salt),
    decodeIdentityKey sd.localIdentityPublic = .ok localIk ∧
    sd.remoteIdentityPublic.isEmpty = false ∧
    decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk ∧
    pops.trExtract sd (evalIsSelfSend sd recipientName senderName) = .ok tr ∧
    tr.ratchet.receiverChains.length < 5 ∧
    (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none ∧
    tr.ratchet.senderChain = some oldSc ∧
    pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey
      oldSc.ratchetKey.privateKey = .ok (rk1, recvCk) ∧
    pops.createChainEval rk1 sm.senderRatchetKey
      ⟨clampScalar ⟨tape.take 32, h32⟩⟩ = .ok (rk2, sendCk) ∧
    evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape = some (rs', recvCk) ∧
    pops.consumeMkEval F sm.senderRatchetKey recvCk sm.counter msgType rs' = (.ok mkg, rs2) ∧
    recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut ∧
    pops.spqrRecvTerminates tr.pqrState sm.pqRatchet ∧
    recvKeyToSalt? spqrOut.key = some salt ∧
    pops.verifyMacEval F sm
      (serializeProtocolAddresses uuidTryParse senderName senderDev32 recipientName recipientDev32)
      tr.remoteIdentityKey tr.localIdentityKey
      (evalMkgGenerateKeys F (.seed mkg) salt).macKey = false

/-- Strengthened `AbiSpec` for `try_decrypt_with_state<Coins>` on the MAC-failure
path: preserves `MacFailSpeOwn` (`tag = 24 ≠ 23`) instead of erasing the error
tag into `PollReadyVecResultOwn ... none`. -/
def tryDecryptMacFailSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64)
    (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := tryDecryptStackNeed m pops
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = statePtr ∧ rb.x2 = senderPtr ∧ rb.x3 = receiverPtr ∧
      rb.x4 = smPtr ∧ rb.x5.truncate 8 = messageTypeByte msgType ∧ rb.x6 = sessType ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      statePtr ≠ 0#64 ∧ statePtr.toNat % 8 = 0 ∧
      senderPtr ≠ 0#64 ∧ senderPtr.toNat % 8 = 0 ∧
      receiverPtr ≠ 0#64 ∧ receiverPtr.toNat % 8 = 0 ∧
      smPtr ≠ 0#64 ∧ smPtr.toNat % 8 = 0 ∧
      smAddrs = sm.addresses ∧
      TryDecryptWithStateBounded F K pops sd sm senderName recipientName tape ∧
      TryDecryptMacFailPath F K pops sd sm msgType
        senderName senderDev32 recipientName recipientDev32 tape ∧
      tryDecryptPhysCost pops sm.ciphertext.length ≤ physAvail ∧
      tryDecryptSlotsCost pops sm.ciphertext.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    SessionStructureOwn m.Block statePtr .full sd ∗
    ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
    ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
    SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
    CoinsState pl dqTape nextPtr tape ∗
    CliHwStorageInv pl ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ (pa sa : Nat) (sdErr : ProtoSessionData) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa ∧
        slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa⌝ ∗
      MacFailSpeOwn m.Block sretPtr ∗
      SessionStructureOwn m.Block statePtr .full sdErr ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
      CoinsState pl dqTape np' tp' ∗
      CliHwStorageInv pl ∗
      m.Heap pa sa

/-! ## 1. V2 Infrastructure: `CallCfg`, V1→V2 Bridge, Macros, & Mod-16 Lift -/

def tdMcs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Nat :=
  4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed

abbrev tdCfg {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : VDec.V2.CallCfg :=
  VDec.V2.CallCfg.ofFn pl cliHandshakeTryDecryptMachCFG cliHandshakeTryDecryptHints (tdMcs m pops)

abbrev tdCfg0 : VDec.V2.CallCfg where
  symAddr        := fun _ => 0#64
  symSig?        := VDec.V2.symSigOfSigs cliHandshakeTryDecryptMachCFG.symSigs
  maxCalleeStack := 0
  sretSyms       := cliHandshakeTryDecryptMachCFG.sretSyms
  flavor         := .sysv
  retCount       := cliHandshakeTryDecryptHints.retRegs.length
  symSimdSig     := VDec.Lift.symSimdSigOf cliHandshakeTryDecryptMachCFG.symSimdSigs
  vretCount      := cliHandshakeTryDecryptHints.retVRegs.length

abbrev tdWp {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)
    (blk : Nat) (args : List VDec.IR.Val) : SepProp :=
  VDec.V2.wpBlock onExit (tdCfg pl m pops) cliHandshakeTryDecryptIR ab retPost blk args tailPost

abbrev cLocs : Nat → List RegLoc
  | 0 => []
  | 1 => [.x 0]
  | 2 => [.x 0, .x 1]
  | 3 => [.x 0, .x 1, .x 2]
  | 4 => [.x 0, .x 1, .x 2, .x 3]
  | 5 => [.x 0, .x 1, .x 2, .x 3, .x 4]
  | 6 => [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5]
  | 7 => [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5, .x 6]
  | n => RegLoc.gprs n

abbrev v1Sig (nArgs nRets stackNeed : Nat) : CallSig where
  argLocs   := cLocs nArgs
  retLocs   := cLocs nRets
  stackNeed := stackNeed
  flavor    := .sysv

abbrev v1SigSret (nArgs nRets stackNeed : Nat) : CallSig where
  argLocs   := .sret :: cLocs nArgs
  retLocs   := cLocs nRets
  stackNeed := stackNeed
  flavor    := .sysv

def v1CallSpec (nArgs nRets maxStack : Nat) (abi : AbiSpec) : CallSpec where
  sig  := v1Sig nArgs nRets maxStack
  pre  := fun args => abi.pre (CallSig.regsOfVals (cLocs nArgs) args)
  post := fun args rets =>
    abi.post (CallSig.regsOfVals (cLocs nArgs) args) (CallSig.regsOfVals (cLocs nRets) rets)

def v1CallSpecSret (nArgs nRets maxStack : Nat) (abi : AbiSpec) : CallSpec where
  sig  := v1SigSret nArgs nRets maxStack
  pre  := fun args => abi.pre (CallSig.regsOfVals (.sret :: cLocs nArgs) args)
  post := fun args rets =>
    abi.post (CallSig.regsOfVals (.sret :: cLocs nArgs) args)
      (CallSig.regsOfVals (cLocs nRets) rets)

theorem fnSpecAt_v1 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (nArgs nRets maxStack : Nat) {abi : AbiSpec} (hstack : abi.stackNeed ≤ maxStack)
    (hok : AbiCallOk onExit entry ctx abi)
    (hpre : ∀ rb, abi.pre (CallSig.regsOfVals (cLocs nArgs)
      ((cLocs nArgs).map (RegLoc.read rb))) = abi.pre rb := by intros; rfl)
    (hpost : ∀ rb rb', abi.post rb rb' =
        abi.post (CallSig.regsOfVals (cLocs nArgs) ((cLocs nArgs).map (RegLoc.read rb)))
          (CallSig.regsOfVals (cLocs nRets) ((cLocs nRets).map (RegLoc.read rb'))) :=
      by intros; rfl) :
    ctx ⊢ FnSpecAt onExit entry (v1CallSpec nArgs nRets maxStack abi) :=
  fnSpecAt_of_abiCallOk_conseq hstack (fun rb => Entails.of_eq (hpre rb))
    (fun rb rb' _ => Entails.of_eq (hpost rb rb')) hok

theorem fnSpecAt_v1Sret {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (nArgs nRets maxStack : Nat) {abi : AbiSpec} (hstack : abi.stackNeed ≤ maxStack)
    (hok : AbiCallOk onExit entry ctx abi)
    (hpre : ∀ rb, abi.pre (CallSig.regsOfVals (.sret :: cLocs nArgs)
      ((.sret :: cLocs nArgs).map (RegLoc.read rb))) = abi.pre rb := by intros; rfl)
    (hpost : ∀ rb rb', abi.post rb rb' =
        abi.post (CallSig.regsOfVals (.sret :: cLocs nArgs)
            ((.sret :: cLocs nArgs).map (RegLoc.read rb)))
          (CallSig.regsOfVals (cLocs nRets) ((cLocs nRets).map (RegLoc.read rb'))) :=
      by intros; rfl) :
    ctx ⊢ FnSpecAt onExit entry (v1CallSpecSret nArgs nRets maxStack abi) :=
  fnSpecAt_of_abiCallOk_conseq hstack (fun rb => Entails.of_eq (hpre rb))
    (fun rb rb' _ => Entails.of_eq (hpost rb rb')) hok

theorem td_checkCall {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (sym : VDec.IR.SymId) (nArgs nRets : Nat) (abi : AbiSpec)
    (h0 : VDec.V2.CallCfg.checkCall tdCfg0 (some sym) nArgs nRets (v1Sig nArgs nRets 0)
        false (tdCfg0.symSimdSig sym).1 0 = true) :
    VDec.V2.CallCfg.checkCall (tdCfg pl m pops) (some sym) nArgs nRets
        (v1CallSpec nArgs nRets (tdMcs m pops) abi).sig
        false ((tdCfg pl m pops).symSimdSig sym).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.checkCall, tdCfg, tdCfg0, VDec.V2.CallCfg.ofFn, CallSig.fitsCall,
    v1CallSpec, v1Sig] at h0 ⊢
  simpa using h0

theorem td_checkCallSret {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (sym : VDec.IR.SymId) (nArgs nRets : Nat) (abi : AbiSpec)
    (h0 : VDec.V2.CallCfg.checkCall tdCfg0 (some sym) (nArgs + 1) nRets
        (v1SigSret nArgs nRets 0) false (tdCfg0.symSimdSig sym).1 0 = true) :
    VDec.V2.CallCfg.checkCall (tdCfg pl m pops) (some sym) (nArgs + 1) nRets
        (v1CallSpecSret nArgs nRets (tdMcs m pops) abi).sig
        false ((tdCfg pl m pops).symSimdSig sym).1 0 = true := by
  dsimp only [VDec.V2.CallCfg.checkCall, tdCfg, tdCfg0, VDec.V2.CallCfg.ofFn, CallSig.fitsCall,
    v1CallSpecSret, v1SigSret] at h0 ⊢
  simpa using h0

theorem hide_hyp {Q : SepProp} : Q ⊢ ∃ₛ K : SepProp, ⌜K ⊢ Q⌝ ∗ K :=
  Entails.trans (pure_sepConj_intro_left Entails.rfl Entails.rfl)
    (sepExists_intro (fun K => ⌜K ⊢ Q⌝ ∗ K) Q)

theorem u_split {p q : BitVec 64} {k m n : Nat} (hk : m + n = k)
    (hq : q = p + BitVec.ofNat 64 m) :
    ptsToUninit p k ⊢ ptsToUninit p m ∗ ptsToUninit q n := by
  subst hk; subst hq
  simpa [Nat.add_sub_cancel_left] using
    VDec.V2.ptsToUninit_split2_zero (base := p) (total := m + n) (len := m) (Nat.le_add_right m n)

theorem u_merge {p q : BitVec 64} {m n k : Nat} (hk : m + n = k)
    (hq : q = p + BitVec.ofNat 64 m) :
    (ptsToUninit p m ∗ ptsToUninit q n) ⊢ ptsToUninit p k := by
  subst hk; subst hq; exact ptsToUninit_merge

theorem u_split_ab0 {p : BitVec 64} {k m n : Nat} (hk : m + n = k := by rfl) :
    ptsToUninit p k ⊢ ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n :=
  u_split hk rfl

theorem u_merge_ab0 {p : BitVec 64} {m n k : Nat} (hk : m + n = k := by rfl) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) ⊢ ptsToUninit p k :=
  u_merge hk rfl

theorem u_split_ab {p : BitVec 64} {off k m n off2 : Nat}
    (hk : m + n = k := by rfl) (ho : off + m = off2 := by rfl) :
    ptsToUninit (p + BitVec.ofNat 64 off) k ⊢
      ptsToUninit (p + BitVec.ofNat 64 off) m ∗ ptsToUninit (p + BitVec.ofNat 64 off2) n :=
  u_split hk (by subst ho; rw [BitVec.add_assoc]; congr 1; exact BitVec.ofNat_add off m)

theorem u_merge_ab {p : BitVec 64} {off m n k off2 : Nat}
    (hk : m + n = k := by rfl) (ho : off + m = off2 := by rfl) :
    (ptsToUninit (p + BitVec.ofNat 64 off) m ∗ ptsToUninit (p + BitVec.ofNat 64 off2) n) ⊢
      ptsToUninit (p + BitVec.ofNat 64 off) k :=
  u_merge hk (by subst ho; rw [BitVec.add_assoc]; congr 1; exact BitVec.ofNat_add off m)

theorem ab_add (base : BitVec 64) {a b c : Nat}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

theorem ptsTo_ab_add (base : BitVec 64) {a b c : Nat} {dq : Dfrac} {bs : List (BitVec 8)}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    ptsTo (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 c) dq bs :=
  Entails.of_eq (congrArg (fun p => ptsTo p dq bs) (ab_add base h))

theorem ptsToU32_ab_add (base : BitVec 64) {a b c : Nat} {dq : Dfrac} {v : BitVec 32}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    ptsToU32 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) dq v ⊢
      ptsToU32 (base + BitVec.ofNat 64 c) dq v :=
  Entails.of_eq (congrArg (fun p => ptsToU32 p dq v) (ab_add base h))

theorem ptsToU64_ab_add (base : BitVec 64) {a b c : Nat} {dq : Dfrac} {v : BitVec 64}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    ptsToU64 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) dq v ⊢
      ptsToU64 (base + BitVec.ofNat 64 c) dq v :=
  Entails.of_eq (congrArg (fun p => ptsToU64 p dq v) (ab_add base h))

theorem ptsTo_ab_off_eq {base off1 off2 : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (h : off1 = off2 := by decide) :
    ptsTo (base + off1) dq bs ⊢ ptsTo (base + off2) dq bs :=
  Entails.of_eq (congrArg (fun o => ptsTo (base + o) dq bs) h)

theorem ptsTo_of_w128 {p : BitVec 64} {bs : List (BitVec 8)} (h16 : bs.length = 16) :
    ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ⊢ ptsTo p .full bs :=
  Entails.of_eq (congrArg (ptsTo p .full) (leBytes128_word128_exact h16))

theorem u_reclaim1 (p : BitVec 64) (b : BitVec 8) :
    ptsTo p .full [b] ⊢ |==> ptsToUninit p 1 := ptsTo_reclaim_len 1 rfl
theorem u_reclaim2 (p : BitVec 64) (w : BitVec 16) :
    ptsTo p .full (leBytes16 w) ⊢ |==> ptsToUninit p 2 := ptsTo_reclaim_len 2 (by simp [leBytes16])
theorem u_reclaim4 (p : BitVec 64) (w : BitVec 32) :
    ptsTo p .full (leBytes32 w) ⊢ |==> ptsToUninit p 4 := ptsTo_reclaim_len 4 (by simp [leBytes32])
theorem u_reclaim8 (p : BitVec 64) (w : BitVec 64) :
    ptsTo p .full (leBytes64 w) ⊢ |==> ptsToUninit p 8 := ptsTo_reclaim_len 8 (by simp [leBytes64])
theorem u_reclaim16 (p : BitVec 64) (w : BitVec 128) :
    ptsTo p .full (leBytes128 w) ⊢ |==> ptsToUninit p 16 := ptsTo_reclaim_len 16 (by simp [leBytes128])

theorem td_loadPairQ {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
    {K : List VDec.IR.Val → SepProp} (dq : Dfrac) (p1 p2 : BitVec 64) {bs1 bs2 : List (BitVec 8)}
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 16#64)
    (h1 : bs1.length = 16) (h2 : bs2.length = 16) :
    (ptsTo p1 dq bs1 ∗ ptsTo p2 dq bs2 ∗
      ((ptsTo p1 dq bs1 ∗ ptsTo p2 dq bs2) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest
          (.v128 (word128OfBytesLE bs2 0) :: .v128 (word128OfBytesLE bs1 0) :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.loadPairQ addrIdx :: rest) env K := by
  subst hp1; subst hp2; exact VDec.V2.wpOpsG_loadPairQ (A := VDec.V2.arm64V2Arch) h1 h2

theorem td_loadPair64 {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
    {K : List VDec.IR.Val → SepProp} (dq : Dfrac) (p1 p2 : BitVec 64) {bs1 bs2 : List (BitVec 8)}
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 8#64)
    (h1 : bs1.length = 8) (h2 : bs2.length = 8) :
    (ptsTo p1 dq bs1 ∗ ptsTo p2 dq bs2 ∗
      ((ptsTo p1 dq bs1 ∗ ptsTo p2 dq bs2) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest
          (.i64 (word64OfBytesLE bs2 0) :: .i64 (word64OfBytesLE bs1 0) :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.loadPair64 addrIdx :: rest) env K := by
  subst hp1; subst hp2; exact VDec.V2.wpOpsG_loadPair64 (A := VDec.V2.arm64V2Arch) h1 h2

theorem td_storePairQ_split {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat} {rest : List VDec.IR.Op}
    {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp} (p1 p2 : BitVec 64)
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 16#64) :
    (ptsToUninit p1 16 ∗ ptsToUninit p2 16 ∗
      ((ptsTo p1 .full (leBytes128 (VDec.IR.envGet env val1Idx).as128) ∗
        ptsTo p2 .full (leBytes128 (VDec.IR.envGet env val2Idx).as128)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.storePairQ addrIdx val1Idx val2Idx :: rest) env K := by
  subst hp1; subst hp2; exact VDec.V2.wpOpsG_storePairQ_split_uninit (A := VDec.V2.arm64V2Arch)

theorem td_storePair64_uninit {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat} {rest : List VDec.IR.Op}
    {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp} (p1 p2 : BitVec 64)
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 8#64) :
    (ptsToUninit p1 16 ∗
      ((ptsTo p1 .full (leBytes64 (VDec.IR.envGet env val1Idx).as64) ∗
        ptsTo p2 .full (leBytes64 (VDec.IR.envGet env val2Idx).as64)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.storePair64 addrIdx val1Idx val2Idx :: rest) env K := by
  subst hp1; subst hp2; exact VDec.V2.wpOpsG_storePair64_uninit (A := VDec.V2.arm64V2Arch)

theorem td_storePair64_split {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat} {rest : List VDec.IR.Op}
    {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp} (p1 p2 : BitVec 64)
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 8#64) :
    (ptsToUninit p1 8 ∗ ptsToUninit p2 8 ∗
      ((ptsTo p1 .full (leBytes64 (VDec.IR.envGet env val1Idx).as64) ∗
        ptsTo p2 .full (leBytes64 (VDec.IR.envGet env val2Idx).as64)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.storePair64 addrIdx val1Idx val2Idx :: rest) env K := by
  subst hp1; subst hp2; exact VDec.V2.wpOpsG_storePair64_split_uninit (A := VDec.V2.arm64V2Arch)

abbrev tdAbiOf {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {abi : AbiSpec}
    (_ : AbiCallOk onExit entry ctx abi) : AbiSpec := abi

scoped macro "td_call_dsimp" spec:ident : tactic =>
  `(tactic| dsimp only [tdAbiOf, v1CallSpec, v1CallSpecSret, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal,
    VDec.IR.envGetList, VDec.IR.envGet, VDec.IR.Val.as64, VDec.IR.Val.as128, List.getD,
    List.map, Option.getD, CallSig.regsOfVals, cLocs, RegLoc.write, AtomSep.ABI.V2.writeGpr8,
    AbiVal.as64, $spec:ident])

set_option hygiene false in
scoped macro "td_call" sym:num "," nArgs:num "," nRets:num "," spec:ident "," hok:term : tactic => do
  let wpLem ← match nRets.getNat with
    | 0 => pure (Lean.mkIdent ``VDec.V2.wpOpsG_call_0)
    | 1 => pure (Lean.mkIdent ``VDec.V2.wpOpsG_call_1)
    | 2 => pure (Lean.mkIdent ``VDec.V2.wpOpsG_call_2)
    | _ => Lean.Macro.throwUnsupported
  `(tactic| (
      have __hok := $hok
      have __hfn : ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr $sym)
          (v1CallSpec $nArgs $nRets (tdMcs m pops) (tdAbiOf __hok)) :=
        fnSpecAt_v1 $nArgs $nRets (tdMcs m pops) (by dsimp [$spec:ident, tdMcs]; omega) __hok
      iDestruct (__hfn) with [#hctx] as #__hfnP
      iApply ($wpLem (A := VDec.V2.arm64V2Arch) (v1CallSpec $nArgs $nRets (tdMcs m pops) (tdAbiOf __hok))
        (td_checkCall pl m pops $sym $nArgs $nRets (tdAbiOf __hok) (by decide +kernel)))
      iSplit; · iAssumption
      iClear __hfnP; td_call_dsimp $spec:ident; clear __hfn __hok))

set_option hygiene false in
scoped macro "td_call_sret" sym:num "," nArgs:num "," nRets:num "," spec:ident "," hok:term : tactic =>
  `(tactic| (
    have __hok := $hok
    have __hfn : ctx ⊢ FnSpecAt onExit ((tdCfg pl m pops).symAddr $sym)
        (v1CallSpecSret $nArgs $nRets (tdMcs m pops) (tdAbiOf __hok)) :=
      fnSpecAt_v1Sret $nArgs $nRets (tdMcs m pops) (by dsimp [$spec:ident, tdMcs]; omega) __hok
    iDestruct (__hfn) with [#hctx] as #__hfnP
    iApply (VDec.V2.wpOpsG_call_0 (A := VDec.V2.arm64V2Arch)
      (v1CallSpecSret $nArgs $nRets (tdMcs m pops) (tdAbiOf __hok))
      (td_checkCallSret pl m pops $sym $nArgs $nRets (tdAbiOf __hok) (by decide +kernel)))
    iSplit; · iAssumption
    iClear __hfnP; td_call_dsimp $spec:ident; clear __hfn __hok))

set_option hygiene false in
scoped macro "td_dealloc" ptr:term "," cap:term "," pa:term "," sa:term "," hnz:term "," "[" hs:ident+ "]" : tactic =>
  `(tactic| (
      td_call 1, 3, 0, freeBlockNoRefundSpec, (td_dealloc_no_refund_ok m $ptr $cap $pa $sa E.hpl E.hrt E.hm)
      iSplitL [$hs*]
      · iSplit; · exact ⟨rfl, $hnz⟩
        iFrame
      iIntros hheap))

set_option hygiene false in
scoped macro "td_noAllocShim" : tactic =>
  `(tactic| (
      td_call 2, 0, 0, rustNoAllocShimSpec, (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) E.hpl.runtime E.hrt)
      iSplitL []; · iPureIntro
      iIntros _))

scoped macro "td_jump" irBlk:ident : tactic =>
  `(tactic| (unfold $irBlk; wp_jump))

set_option hygiene false in
scoped macro "td_hide" hS:ident "[" hs:ident+ "]" : tactic => do
  let hEq := Lean.mkIdent (hS.getId.appendAfter "_eq")
  let hK := Lean.mkIdent (hS.getId.appendAfter "_K")
  let pS ← `(ipat| $hS:ident)
  let pK ← `(ipat| % $hK:ident)
  let pEq ← `(ipat| % $hEq:ident)
  if hs.size == 1 then
    let h0 := hs[0]!
    let w0 ← `(ipmWithHyp| $h0:ident)
    `(tactic| iDestruct (hide_hyp) with [$w0] as ⟨$pK, [$pEq $pS]⟩)
  else
    let h0 := hs[0]!
    let hrest := hs.extract 1 hs.size
    let wS ← `(ipmWithHyp| $hS:ident)
    `(tactic| (iCombine $h0 $hrest* as $hS; iDestruct (hide_hyp) with [$wS] as ⟨$pK, [$pEq $pS]⟩))

set_option hygiene false in
scoped macro "td_unhide" hS:ident "[" hs:ident+ "]" : tactic => do
  let hEq := Lean.mkIdent (hS.getId.appendAfter "_eq")
  let wS ← `(ipmWithHyp| $hS:ident)
  let rec buildPat (acc : Lean.TSyntax `ipat) : List Lean.Ident → Lean.MacroM (Lean.TSyntax `ipat)
    | [] => return acc
    | x :: xs => do buildPat (← `(ipat| [$acc $x:ident])) xs
  match hs.toList with
  | [] => Lean.Macro.throwUnsupported
  | x :: xs => do
    let pat ← buildPat (← `(ipat| $x:ident)) xs
    `(tactic| iDestruct ($hEq) with [$wS] as $pat)

scoped macro "u_split_l" p:term "," off:num "," "[" ns:num,* "]" : term => do
  let nums := ns.getElems.map (·.getNat)
  let rec build (cur : Nat) (rem : List Nat) : Lean.MacroM Lean.Term :=
    match rem with
    | [] | [_] => `(Entails.rfl)
    | n :: rest => do
      let total := n + rest.foldl (· + ·) 0
      let sub ← build (cur + n) rest
      let curL := Lean.Syntax.mkNumLit (toString cur)
      let totL := Lean.Syntax.mkNumLit (toString total)
      let nL := Lean.Syntax.mkNumLit (toString n)
      let remL := Lean.Syntax.mkNumLit (toString (total - n))
      let nxtL := Lean.Syntax.mkNumLit (toString (cur + n))
      `(Entails.trans
          (u_split_ab (p := $p) (off := $curL) (k := $totL) (m := $nL) (n := $remL)
            (off2 := $nxtL) rfl rfl)
          (sepConj_mono_right _ $sub))
  build off.getNat nums.toList

scoped macro "u_split_l0" p:term "," "[" ns:num,* "]" : term => do
  let nums := ns.getElems.map (·.getNat) |>.toList
  match nums with
  | [] | [_] => `(Entails.rfl)
  | n0 :: rest => do
    let total := n0 + rest.foldl (· + ·) 0
    let totL := Lean.Syntax.mkNumLit (toString total)
    let n0L := Lean.Syntax.mkNumLit (toString n0)
    let remL := Lean.Syntax.mkNumLit (toString (total - n0))
    let restLits := rest.toArray.map (fun k => Lean.Syntax.mkNumLit (toString k))
    `(Entails.trans (u_split_ab0 (p := $p) (k := $totL) (m := $n0L) (n := $remL) rfl)
        (sepConj_mono_right _ (u_split_l $p, $n0L, [$restLits,*])))

scoped macro "u_merge_l" p:term "," off:num "," "[" ns:num,* "]" : term => do
  let nums := ns.getElems.map (·.getNat) |>.toList
  match nums with
  | [] | [_] => `(Entails.rfl)
  | n0 :: rest => do
    let base := off.getNat
    let baseL := Lean.Syntax.mkNumLit (toString base)
    let rec go (acc : Nat) (t : Lean.Term) : List Nat → Lean.MacroM Lean.Term
      | [] => return t
      | n :: rs => do
        let mL := Lean.Syntax.mkNumLit (toString acc)
        let nL := Lean.Syntax.mkNumLit (toString n)
        let kL := Lean.Syntax.mkNumLit (toString (acc + n))
        let o2L := Lean.Syntax.mkNumLit (toString (base + acc))
        let step ← `(Entails.trans (sepConj_mono_left _ $t)
          (u_merge_ab (p := $p) (off := $baseL) (m := $mL) (n := $nL) (k := $kL)
            (off2 := $o2L) rfl rfl))
        go (acc + n) step rs
    go n0 (← `(Entails.rfl)) rest

scoped macro "u_merge_l0" p:term "," n0:num "," "[" ns:num,* "]" : term => do
  let nums := ns.getElems.map (·.getNat) |>.toList
  let rec go (acc : Nat) (t : Lean.Term) : List Nat → Lean.MacroM Lean.Term
    | [] => return t
    | n :: rs => do
      let mL := Lean.Syntax.mkNumLit (toString acc)
      let nL := Lean.Syntax.mkNumLit (toString n)
      let kL := Lean.Syntax.mkNumLit (toString (acc + n))
      let step ← `(Entails.trans (sepConj_mono_left _ $t)
        (u_merge_ab0 (p := $p) (m := $mL) (n := $nL) (k := $kL) rfl))
      go (acc + n) step rs
  go n0.getNat (← `(Entails.rfl)) nums

set_option hygiene false in
scoped macro "td_ldq" a:num "," b:num "," h1:term "," h2:term "," "[" x:ident y:ident "]" : tactic => do
  let px ← `(ipat| $x:ident); let py ← `(ipat| $y:ident)
  `(tactic| (
    iApply (td_loadPairQ .full (ab 0 + BitVec.ofNat 64 $a) (ab 0 + BitVec.ofNat 64 $b)
      (by rfl) (ab_add (ab 0) (a := $a) (b := 16) (c := $b) rfl).symm $h1 $h2)
    iFrame [$x $y]; iIntros [$px $py]; wp_steps))

set_option hygiene false in
scoped macro "td_stq" a:num "," b:num "," "[" x:ident y:ident "]" : tactic => do
  let px ← `(ipat| $x:ident); let py ← `(ipat| $y:ident)
  `(tactic| (
    iApply (td_storePairQ_split (ab 0 + BitVec.ofNat 64 $a) (ab 0 + BitVec.ofNat 64 $b)
      (by rfl) (ab_add (ab 0) (a := $a) (b := 16) (c := $b) rfl).symm)
    iFrame [$x $y]; iIntros [$px $py]; wp_steps))

set_option hygiene false in
scoped macro "td_ld64" a:num "," b:num "," h1:term "," h2:term "," "[" x:ident y:ident "]" : tactic => do
  let px ← `(ipat| $x:ident); let py ← `(ipat| $y:ident)
  `(tactic| (
    iApply (td_loadPair64 .full (ab 0 + BitVec.ofNat 64 $a) (ab 0 + BitVec.ofNat 64 $b)
      (by rfl) (ab_add (ab 0) (a := $a) (b := 8) (c := $b) rfl).symm $h1 $h2)
    iFrame [$x $y]; iIntros [$px $py]; wp_steps))

set_option hygiene false in
scoped macro "td_st64" a:num "," b:num "," "[" x:ident y:ident "]" : tactic => do
  let px ← `(ipat| $x:ident); let py ← `(ipat| $y:ident)
  `(tactic| (
    iApply (td_storePair64_split (ab 0 + BitVec.ofNat 64 $a) (ab 0 + BitVec.ofNat 64 $b)
      (by rfl) (ab_add (ab 0) (a := $a) (b := 8) (c := $b) rfl).symm)
    iFrame [$x $y]; iIntros [$px $py]; wp_steps))

set_option hygiene false in
scoped macro "td_w128" h:ident "," hlen:term : tactic => do
  let w ← `(ipmWithHyp| $h:ident); let p ← `(ipat| $h:ident)
  `(tactic| iDestruct (ptsTo_of_w128 $hlen) with [$w] as $p)

set_option hygiene false in
scoped macro "td_ab" h:ident "," a:num "," b:num "," c:num : tactic => do
  let w ← `(ipmWithHyp| $h:ident); let p ← `(ipat| $h:ident)
  `(tactic| iDestruct (ptsTo_ab_add (ab 0) (a := $a) (b := $b) (c := $c) rfl) with [$w] as $p)

set_option hygiene false in
scoped macro "td_ab32" h:ident "," a:num "," b:num "," c:num : tactic => do
  let w ← `(ipmWithHyp| $h:ident); let p ← `(ipat| $h:ident)
  `(tactic| iDestruct (ptsToU32_ab_add (ab 0) (a := $a) (b := $b) (c := $c) rfl) with [$w] as $p)

set_option hygiene false in
scoped macro "td_ab64" h:ident "," a:num "," b:num "," c:num : tactic => do
  let w ← `(ipmWithHyp| $h:ident); let p ← `(ipat| $h:ident)
  `(tactic| iDestruct (ptsToU64_ab_add (ab 0) (a := $a) (b := $b) (c := $c) rfl) with [$w] as $p)

set_option hygiene false in
scoped macro "td_rec" n:num "," h:ident "," r:ident : tactic => do
  let w ← `(ipmWithHyp| $h:ident); let p ← `(ipat| $r:ident)
  match n.getNat with
  | 1  => `(tactic| iMod (u_reclaim1 _ _) with [$w] as $p)
  | 2  => `(tactic| iMod (u_reclaim2 _ _) with [$w] as $p)
  | 4  => `(tactic| iMod (u_reclaim4 _ _) with [$w] as $p)
  | 8  => `(tactic| iMod (u_reclaim8 _ _) with [$w] as $p)
  | 16 => `(tactic| iMod (u_reclaim16 _ _) with [$w] as $p)
  | _  => Lean.Macro.throwUnsupported

set_option hygiene false in
scoped macro "td_recl" n:num "," hlen:term "," h:ident "," r:ident : tactic => do
  let w ← `(ipmWithHyp| $h:ident); let p ← `(ipat| $r:ident)
  `(tactic| iMod (ptsTo_reclaim_len $n $hlen) with [$w] as $p)

set_option hygiene false in
scoped macro "td_merge" off:num "," "[" ns:num,* "]" "," "[" hs:ident+ "]" "," dst:ident : tactic => do
  let h0 := hs[0]!; let hrest := hs.extract 1 hs.size
  let w ← `(ipmWithHyp| $dst:ident); let p ← `(ipat| $dst:ident)
  `(tactic| (iCombine $h0 $hrest* as $dst; iDestruct (u_merge_l (ab 0), $off, [$ns,*]) with [$w] as $p))

set_option hygiene false in
scoped macro "td_merge0" n0:num "," "[" ns:num,* "]" "," "[" hs:ident+ "]" "," dst:ident : tactic => do
  let h0 := hs[0]!; let hrest := hs.extract 1 hs.size
  let w ← `(ipmWithHyp| $dst:ident); let p ← `(ipat| $dst:ident)
  `(tactic| (iCombine $h0 $hrest* as $dst; iDestruct (u_merge_l0 (ab 0), $n0, [$ns,*]) with [$w] as $p))

/-- V2 soundness lift for `tryDecryptWithStateAtom` supplying `AllocaBaseBoundsMod16Ok`
(needed for its `28:1380` alloca whose base is `12 mod 16`) directly into `AbiCallOk`. -/
theorem td_lift_mod16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (abi : AbiSpec) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded tryDecryptWithStateAtom pl)
    (hstack : abi.stackNeed = cliHandshakeTryDecryptHints.layout.frameSize + tdMcs m pops)
    (hpre_eq : ∀ rb, abi.pre (CallSig.regsOfVals (cLocs 7)
      ((cLocs 7).map (RegLoc.read rb))) = abi.pre rb)
    (hpost_eq : ∀ rb rb', abi.post (CallSig.regsOfVals (cLocs 7)
      ((cLocs 7).map (RegLoc.read rb))) {} = abi.post rb rb')
    (hok : ∀ (ab : AllocaId → BitVec 64) (a0 a1 a2 a3 a4 a5 a6 : BitVec 64),
      AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
        cliHandshakeTryDecryptHints.layout.allocaOffs ab →
      (ctx ∗ abi.pre (CallSig.regsOfVals (cLocs 7)
          [.gpr a0, .gpr a1, .gpr a2, .gpr a3, .gpr a4, .gpr a5, .gpr a6]) ∗
        ptsToUninit (ab 0) 1380) ⊢
      tdWp pl m pops ab
        (fun _ => abi.post (CallSig.regsOfVals (cLocs 7)
            [.gpr a0, .gpr a1, .gpr a2, .gpr a3, .gpr a4, .gpr a5, .gpr a6]) {} ∗
          ptsToUninit (ab 0) 1380)
        (fun _ => abi.post (CallSig.regsOfVals (cLocs 7)
          [.gpr a0, .gpr a1, .gpr a2, .gpr a3, .gpr a4, .gpr a5, .gpr a6]) {})
        0 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6]) :
    AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx abi := by
  let mcs := tdMcs m pops
  let hints' : VDec.Lift.FnHints :=
    { cliHandshakeTryDecryptHints with
      layout := { cliHandshakeTryDecryptHints.layout with maxCalleeStack := mcs } }
  let cfg := tdCfg pl m pops
  let callees := VDec.V2.v2CalleeEnv onExit cfg
  let entryBin : VDec.Lift.FnBlockInHint :=
    { spOff := 0
      symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
                  (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
                  (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
                  (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
                  (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
                  (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)]
      ssaLocs := [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64),
                  (.gpr 4#5, .i64), (.gpr 5#5, .i64), (.gpr 6#5, .i64)]
      hasFlags := false }
  let irSpec : BitVec 64 → VDec.IR.IRCallSpec := fun _ =>
    { pre  := fun args =>
        ⌜∃ a0 a1 a2 a3 a4 a5 a6,
          args = [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6]⌝ ∗
        ctx ∗ abi.pre (CallSig.regsOfVals (cLocs 7) (VDec.V2.abiValsOfVals args))
      post := fun args rv =>
        if rv = [] then abi.post (CallSig.regsOfVals (cLocs 7) (VDec.V2.abiValsOfVals args)) {}
        else ∃ₛ R : SepProp, R }
  let bridgeAbi : AbiSpec := ⟨abi.stackNeed, fun rb => ctx ∗ abi.pre rb, abi.post⟩
  have hdec' := VDec.V2.checkFnDecompiledGotAt_of_checkFnDecompiled
    (VDec.Lift.checkFnDecompiled_withMaxCalleeStack mcs cliHandshakeTryDecrypt_decompiled) rfl
  have hweak : ∀ p ∈ cliHandshakeTryDecryptMachCFG.symSigs, pl.isUndefWeakTarget p.1 = false :=
    VDec.V2.allSigsStrong_ok (by decide)
  have hgotOk : VDec.Lift.GotSlotsOk cliHandshakeTryDecryptMachCFG pl ctx := by
    have h0 : cliHandshakeTryDecryptMachCFG.gotTargets = [] := by decide
    intro t ht; rw [h0] at ht; cases ht
  have hentry' : hints'.blockIns[cliHandshakeTryDecryptMachCFG.entry]? = some entryBin := by
    change cliHandshakeTryDecryptHints.blockIns[0]? = some entryBin; decide
  have hbridge : VDec.Lift.FnAbiBridgeSp hints' entryBin irSpec bridgeAbi .sysv := by
    refine ⟨hstack, fun rb0 => ?_, fun rb0 rb' args retVals _ hvm hret => ?_⟩
    · let args : List VDec.IR.Val :=
        [.i64 rb0.x0, .i64 rb0.x1, .i64 rb0.x2, .i64 rb0.x3, .i64 rb0.x4, .i64 rb0.x5, .i64 rb0.x6]
      refine Entails.trans ?_ (sepExists_intro
        (fun a => ⌜VDec.Lift.valsMatchEntryLocs rb0 entryBin.ssaLocs a⌝ ∗ (irSpec rb0.sp).pre a) args)
      refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_
      dsimp only [irSpec, bridgeAbi]
      refine pure_sepConj_intro_left ⟨rb0.x0, rb0.x1, rb0.x2, rb0.x3, rb0.x4, rb0.x5, rb0.x6, rfl⟩ ?_
      have hv : VDec.V2.abiValsOfVals args = (cLocs 7).map (RegLoc.read rb0) := rfl
      rw [hv, hpre_eq rb0]; exact Entails.rfl
    · have hcons : ∀ {r : BitVec 5} {xs : List VDec.IR.Val} {ls : List (VDec.Lift.Loc × VDec.IR.Ty)},
          VDec.Lift.valsMatchEntryLocs rb0 ((.gpr r, .i64) :: ls) xs →
          ∃ xs', xs = .i64 (rb0.readReg64 (.gpr r)) :: xs' ∧ VDec.Lift.valsMatchEntryLocs rb0 ls xs' := by
        intro r xs ls h; rcases xs with _ | ⟨a, xs'⟩; · exact False.elim h
        cases a <;> first | exact False.elim h | (rcases h with ⟨rfl, h2⟩; exact ⟨xs', rfl, h2⟩)
      obtain ⟨a1, rfl, h1⟩ := hcons hvm; obtain ⟨a2, rfl, h2⟩ := hcons h1
      obtain ⟨a3, rfl, h3⟩ := hcons h2; obtain ⟨a4, rfl, h4⟩ := hcons h3
      obtain ⟨a5, rfl, h5⟩ := hcons h4; obtain ⟨a6, rfl, h6⟩ := hcons h5
      obtain ⟨a7, rfl, h7⟩ := hcons h6
      cases a7 with
      | cons _ _ => exact False.elim h7
      | nil =>
      cases retVals with
      | cons _ _ => exact False.elim hret
      | nil =>
        dsimp only [irSpec, bridgeAbi, ↓reduceIte]
        have hv : VDec.V2.abiValsOfVals
            [.i64 (rb0.readReg64 (.gpr 0#5)), .i64 (rb0.readReg64 (.gpr 1#5)),
             .i64 (rb0.readReg64 (.gpr 2#5)), .i64 (rb0.readReg64 (.gpr 3#5)),
             .i64 (rb0.readReg64 (.gpr 4#5)), .i64 (rb0.readReg64 (.gpr 5#5)),
             .i64 (rb0.readReg64 (.gpr 6#5))] = (cLocs 7).map (RegLoc.read rb0) := rfl
        rw [hv, hpost_eq rb0 rb']; exact Entails.rfl
  have hnonnull : hints'.layout.allAllocasNonNull = true :=
    FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only [mcs, tdMcs]; omega)
  have hinv : ∀ (sp0 : BitVec 64), hints'.layout.checkValid = true →
      hints'.layout.frameSize + hints'.layout.maxCalleeStack ≤ sp0.toNat → sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints'.layout.allocaSizes[i]? = some sz →
        (VDec.Lift.allocaBaseOf hints'.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas hints'.layout.allocaOffs
        (VDec.Lift.allocaBaseOf hints'.layout sp0) := fun sp0 hvalid hcap halign hva =>
    ⟨fun i sz hi => ⟨(VDec.Lift.allocaBaseOf_nonNull hvalid hnonnull hcap hi).2, hva i sz hi⟩,
     VDec.Lift.allocaBaseOf_mod16 hvalid (Nat.le_trans (Nat.le_add_right _ _) hcap) halign⟩
  have hirOk : ∀ sp0 : BitVec 64, VDec.IR.IRFnOkWith
      (AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas hints'.layout.allocaOffs)
      cliHandshakeTryDecryptIR callees (irSpec sp0) := fun sp0 ab args hab => by
    dsimp only [irSpec, VDec.IR.IRReaches]; rw [sepConj_assoc]
    refine VDec.IR.IRReaches.pure_left fun ⟨a0, a1, a2, a3, a4, a5, a6, hargs⟩ => ?_
    subst hargs
    have hall : allocasUninit ab cliHandshakeTryDecryptIR.allocas 0 = ptsToUninit (ab 0) 1380 := by
      simp [cliHandshakeTryDecryptIR, allocasUninit, sepConj_emp]
    rw [hall]
    have hir := VDec.V2.wpBlock_sound (hok ab a0 a1 a2 a3 a4 a5 a6 hab)
    dsimp only [VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map, cliHandshakeTryDecryptIR] at hir ⊢
    rw [sepConj_assoc]
    refine VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun rv => ?_) hir
    · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      by_cases hrv : rv = []
      · subst hrv; simp only [↓reduceIte]; exact Entails.rfl
      · simp only [hrv, ↓reduceIte]; exact sepConj_mono_left _ (sepExists_intro (fun R : SepProp => R) _)
    · by_cases hrv : rv = []
      · subst hrv; simp only [↓reduceIte]; exact Entails.rfl
      · simp only [hrv, ↓reduceIte]; exact sepExists_intro (fun R : SepProp => R) _
  have habi := VDec.Lift.liftFnAtom_sound_tail_gotAt_sp_on
    (fun _ => AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas hints'.layout.allocaOffs)
    tryDecryptWithStateAtom cliHandshakeTryDecryptMachCFG hints' cliHandshakeTryDecryptIR
    (fun _ => callees) irSpec bridgeAbi entryBin hcode hgotOk hdec' cliHandshakeTryDecrypt_all64
    hentry' (VDec.V2.v2CalleeEnv_calleeAbiEnvTailSpOn hven hweak) hbridge hinv hirOk
    (fun _ => VDec.V2.v2CalleeEnv_calleeAddrOk)
  rw [show BitVec.ofNat 64 cliHandshakeTryDecryptMachCFG.entryOff = 0#64 from rfl, BitVec.add_zero] at habi
  rw [AbiCallOk.def_iff] at habi ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (habi rb cap hsp hcap)
  refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
  dsimp only [bridgeAbi]; simp only [sepConj_assoc]
  rw [sepConj_left_comm ctx (regsOwn rb), sepConj_left_comm ctx (StackBelow rb.sp cap)]
  exact Entails.rfl

def tdAllocSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (req align physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = BitVec.ofNat 64 align ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ physAvail ∧ mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 req ∗ block rb'.x0 req ∗
    heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)

theorem td_alloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (req align pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym) ctx
      (tdAllocSpec m.Heap m.Block req align pa sa m.mallocStackNeed) := by
  intro rb cap hsp hcap; dsimp only [tdAllocSpec]
  refine Reaches.mono_pre (by sep_perm :
    _ ⊢ ⌜rb.x0 = BitVec.ofNat 64 req ∧ rb.x1 = BitVec.ofNat 64 align ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
      mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ m.Heap pa sa)) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, h1, hmax, ha16, hareq, hpa, hsa⟩ => ?_
  have hreq_eq : rb.x0.toNat = req := by rw [hx0, ofNat64_toNat (Nat.lt_of_le_of_lt hmax (by decide))]
  have hal_eq : rb.x1.toNat = align := by rw [hx1, ofNat64_toNat (by omega)]
  have hcall := rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm rb cap hsp hcap
  dsimp only [rdlAllocSpec] at hcall
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun _ => ?_) hcall)
  · have hpre : 1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ MAX_MALLOC_REQ ∧ rb.x1.toNat ≤ 16 ∧
        rb.x1.toNat ≤ rb.x0.toNat ∧ mallocPhysCost rb.x0.toNat ≤ pa ∧ mallocSlotsCost rb.x0.toNat ≤ sa :=
      ⟨by omega, by omega, by omega, by omega, by rwa [hreq_eq], by rwa [hreq_eq]⟩
    refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa sa ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) ?_
    exact Entails.trans (sepConj_mono_left _ (pure_sepConj_intro_left hpre Entails.rfl)) (by sep_perm)
  · refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    rw [hreq_eq]
    exact pure_sepConj_elim_left fun ⟨hnz, hal, _, hbnd⟩ => pure_sepConj_intro_left ⟨hnz, hal, hbnd⟩ Entails.rfl

theorem td_dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := VerifiedLibraries.Mallocng.freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

/-! ## 2. Bundled External Proof Environment (`TdEnv`) -/

/-- Bundled external proof context for `try_decrypt_with_state<Coins>` V2 helpers. -/
structure TdEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) where
  hpl      : CliHrmPlacement pl
  hndef_mc : pl.undefWeak "memcpy" = false
  hctx     : ctx ⊢ TryDecryptLoadedCtx pl
  hrt      : ctx ⊢ RuntimeLoadedCtx pl
  hm       : ctx ⊢ m.Ctx
  pext     : CliExtProtocol onExit pl ctx m F K pops abortPre
  hfmt_ok  : ProtocolAddrFmtOk onExit pl ctx m pops
  hmlkem   : pops.allowMlKem

section TdEnvMethods
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
variable {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
variable {pops : CliProtocolModelOps} {abortPre : SepProp}
variable (E : TdEnv (ctx := ctx) m F K pops abortPre)
include E

theorem TdEnv.rodata5 :
    ctx ⊢ ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5AtomId) .discarded
      lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes :=
  Entails.trans (td_ctx_rodata5 E.hctx)
    (roDataAtomLoaded_noRelocs (atom := lanon_f338034f43cf1bed19add95adef97012_5Atom) (pl := pl) (by decide))

theorem TdEnv.dropChainOk (ptr : BitVec 64) (ch : ProtoChainData) (pa sa : Nat) :
    AbiCallOk onExit ((tdCfg pl m pops).symAddr 27) ctx
      (dropGlueChainSpec m.Heap m.Block ptr ch pa sa m.freeStackNeed) := by
  have h : (tdCfg pl m pops).symAddr 27 = pl.atomAddr handshakeDropGlueChainAtom.id := by
    change pl.atomAddr _ + 0#64 = _; exact BitVec.add_zero _
  rw [h]
  exact handshake_drop_glue_chain_of_code m ptr ch pa sa E.hpl (td_ctx_drop_chain E.hctx) E.hrt E.hm

end TdEnvMethods

/-! ## 3. Shared Layout Abbrevs, Pure, Reclaim, & Relocation Helpers -/

/-- Shared stack layout of `tr` fields + `CreateChainResultOwn` at `ab 0 + 28..444`. -/
abbrev TdTrMid (block : BitVec 64 → Nat → SepProp) (b : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1 : List (BitVec 8)) (recvCk : ChainKey) : SepProp :=
  VecProtoChainOwn block (b + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
  OptSenderChainAt (b + 52#64) .full (some oldSc) ∗
  ptsTo (b + 156#64) .full (List.replicate 32 0#8) ∗
  ptsToU64 (b + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
  ptsToU32 (b + 196#64) .full tr.ratchet.previousCounter ∗
  ptsToUninit (b + 200#64) 4 ∗
  RustVecU8Own block (b + 204#64) .full tr.pqrState ∗
  IdentityKeyAt (b + 228#64) .full tr.localIdentityKey ∗
  IdentityKeyAt (b + 260#64) .full tr.remoteIdentityKey ∗
  ptsToUninit (b + 292#64) 80 ∗
  CreateChainResultOwn block (b + 372#64) .full (.ok (rk1, recvCk))

/-- Shared unpacked `SignalMessage` fields at `smPtr`. -/
abbrev SmUnpacked (block : BitVec 64 → Nat → SepProp) (smPtr : BitVec 64) (dqSm : Dfrac)
    (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (pad : List (BitVec 8)) : SepProp :=
  RustVecU8Own block smPtr dqSm sm.pqRatchet ∗
  RustBoxSliceOwn block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
  RustBoxSliceOwn block (smPtr + 0x28#64) dqSm sm.serialized ∗
  PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
  OptBoxSliceOwn block (smPtr + 0x58#64) dqSm smAddrs ∗
  ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
  ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗
  ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
  ptsTo (smPtr + 0x71#64) dqSm pad

theorem vecBacking_full {block : BitVec 64 → Nat → SepProp}
    {p : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} :
    (if cap = 0 then emp else ptsTo p .full bs ∗
      (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (p + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block p cap
       else emp)) =
    (if cap = 0 then emp else ptsTo p .full bs ∗
      ptsToUninit (p + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block p cap) := by
  simp only [↓reduceIte]

theorem mul_104_bv {n : Nat} (h : 104 * n < 2 ^ 64) :
    BitVec.ofNat 64 n * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) =
      BitVec.ofNat 64 (104 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, ofNat64_toNat (by omega),
      show (BitVec.zeroExtend 64 (BitVec.truncate 32 104#64)).toNat = 104 from rfl,
      ofNat64_toNat h, Nat.mul_comm, Nat.mod_eq_of_lt h]

theorem ab0_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab) :
    (ab 0).toNat + 1380 ≤ 2 ^ 64 :=
  Nat.le_trans (hab.toBoundsOk 0 1380 rfl).2 (by decide)

theorem ab0_off_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    {off len : Nat} (hle : off + len ≤ 1380) :
    (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h1380 := ab0_bound hab
  by_cases h0 : len = 0
  · subst h0; simp only [Nat.add_zero]; exact Nat.le_of_lt (ab 0 + BitVec.ofNat 64 off).isLt
  · rw [BitVec.toNat_add, ofNat64_toNat (by omega),
        Nat.mod_eq_of_lt (a := (ab 0).toNat + off) (by omega)]
    omega

theorem ab0_off_ne_zero {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    {off : Nat} (hle : off < 1380) :
    ab 0 + BitVec.ofNat 64 off ≠ 0#64 := by
  have h1380 := ab0_bound hab
  have hnz : ab 0 ≠ 0#64 := (hab.toBoundsOk 0 1380 rfl).1
  have hpos : 0 < (ab 0).toNat := by
    by_contra h0
    exact hnz (BitVec.eq_of_toNat_eq (by rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega))
  intro heq
  have hto : (ab 0 + BitVec.ofNat 64 off).toNat = 0 := by rw [heq]; rfl
  rw [BitVec.toNat_add, ofNat64_toNat (by omega),
      Nat.mod_eq_of_lt (a := (ab 0).toNat + off) (by omega)] at hto
  omega

theorem ab0_align8 {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    {off : Nat} (hmod : off % 8 = 4) (hle : off < 1380) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have h1380 := ab0_bound hab
  have hm16 : (ab 0).toNat % 16 = 28 % 16 := hab.toMod16Ok.mod16 (i := 0) (off := 28) rfl
  rw [BitVec.toNat_add, ofNat64_toNat (by omega),
      Nat.mod_eq_of_lt (a := (ab 0).toNat + off) (by omega)]
  omega

theorem ptsTo_join_step {p q : BitVec 64} {dq : Dfrac} {a b : List (BitVec 8)}
    (hq : q = p + BitVec.ofNat 64 a.length) (hsum : a.length + b.length ≤ 2 ^ 64) :
    (ptsTo p dq a ∗ ptsTo q dq b) = ptsTo p dq (a ++ b) := by
  subst hq; exact (ptsTo_append hsum).symm

theorem reclaim_vec_backing {buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hle : bs.length ≤ cap) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit buf cap := by
  iStart as [hbs hun]
  iMod (ptsTo_reclaim (addr := buf) (bs := bs)) with [hbs] as hu1
  iDestruct (ptsToUninit_merge (addr := buf) (m := bs.length) (n := cap - bs.length)) with [hu1 hun] as hall
  rw [Nat.add_sub_of_le hle]; iModIntro; iExact hall

theorem reclaim_optSenderChain (p : BitVec 64) (sc : Option SenderChain) :
    OptSenderChainAt p .full sc ⊢ |==> ptsToUninit p 104 := by
  cases sc with
  | none =>
    dsimp only [OptSenderChainAt]; iStart as ⟨%pad100, [%hp htag hpad]⟩
    iMod (ptsToU32_to_uninit p 0#32) with [htag] as hu1
    iMod (ptsTo_reclaim_len 100 hp.2) with [hpad] as hu2
    iDestruct (u_merge_ab0 (p := p) (m := 4) (n := 100) (k := 104) rfl) with [hu1 hu2] as hall
    iModIntro; iExact hall
  | some s =>
    dsimp only [OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ChainKeyAt]
    iStart as [%_h0 htag [[%_h1 [[%_h2 hpk] [%_h3 hsk]]] [%_h4 hck hidx]]]
    iMod (ptsToU32_to_uninit p 1#32) with [htag] as hu0
    iMod (ptsTo_reclaim_len 32 s.ratchetKey.publicKey.bytes.toList_length) with [hpk] as hu1
    iMod (ptsTo_reclaim_len 32 s.ratchetKey.privateKey.bytes.toList_length) with [hsk] as hu2
    iMod (ptsTo_reclaim_len (bs := keyToBytes32 s.chainKey.key) 32 (by simp [keyToBytes32])) with [hck] as hu3
    iMod (ptsToU32_to_uninit (p + 68#64 + 32#64) s.chainKey.index) with [hidx] as hu4
    iDestruct (Entails.of_eq (congrArg (ptsToUninit · 32) (ab_add p (a := 4) (b := 32) (c := 36)))) with [hu2] as hu2
    iDestruct (Entails.of_eq (congrArg (ptsToUninit · 4) (ab_add p (a := 68) (b := 32) (c := 100)))) with [hu4] as hu4
    iCombine hu0 hu1 hu2 hu3 hu4 as hall
    iDestruct (u_merge_l0 p, 4, [32, 32, 32, 4]) with [hall] as hall
    iModIntro; iExact hall

theorem reclaim_tr_to_err_slots (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) :
    TripleRatchetOwn block (ab 0 + 28#64) .full tr ⊢
      |==> (VecProtoChainOwn block (ab 0 + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        ptsToUninit (ab 0 + 52#64) 152 ∗ RustVecU8Own block (ab 0 + 204#64) .full tr.pqrState ∗
        ptsToUninit (ab 0 + 228#64) 64) := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn, IdentityKeyAt, PublicKeyAt]
  iStart as [%_h0 ⟨%pad, [%hp hrcs hosc hrk hmfj hpc hpadP]⟩ hpqr [%_h2 hlik] [%_h3 hrik]]
  iMod (reclaim_optSenderChain (ab 0 + 28#64 + 24#64) tr.ratchet.senderChain) with [hosc] as huSc
  iMod (ptsTo_reclaim_len (bs := keyToBytes32 tr.ratchet.rootKey) 32 (by simp [keyToBytes32])) with [hrk] as huRk
  iMod (ptsToU64_to_uninit (ab 0 + 28#64 + 160#64) (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)) with [hmfj] as huMfj
  iMod (ptsToU32_to_uninit (ab 0 + 28#64 + 168#64) tr.ratchet.previousCounter) with [hpc] as huPc
  iMod (ptsTo_reclaim_len 4 hp.2) with [hpadP] as huPad
  iMod (ptsTo_reclaim_len 32 tr.localIdentityKey.publicKey.bytes.toList_length) with [hlik] as huLik
  iMod (ptsTo_reclaim_len 32 tr.remoteIdentityKey.publicKey.bytes.toList_length) with [hrik] as huRik
  rw [ab_add (ab 0) (a := 28) (b := 24) (c := 52), ab_add (ab 0) (a := 28) (b := 128) (c := 156),
      ab_add (ab 0) (a := 28) (b := 160) (c := 188), ab_add (ab 0) (a := 28) (b := 168) (c := 196),
      ab_add (ab 0) (a := 28) (b := 172) (c := 200), ab_add (ab 0) (a := 28) (b := 176) (c := 204),
      ab_add (ab 0) (a := 28) (b := 200) (c := 228), ab_add (ab 0) (a := 28) (b := 232) (c := 260)]
  td_merge 52, [104, 32, 8, 4, 4], [huSc huRk huMfj huPc huPad], hu152
  iDestruct (u_merge_ab (k := 64)) with [huLik huRik] as hu64
  iModIntro; iFrame

theorem pack_tripleRatchet_ab0 (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (tr : TripleRatchet (List (BitVec 8))) (newPub : PublicKey) (newPriv : PrivateKey)
    (rk2Bs : List (BitVec 8)) (sendCk : ChainKey) (newRcs : List ReceiverChain)
    (prevCtr : BitVec 32) (pad4 : List (BitVec 8))
    (hrk2 : rk2Bs.length = 32) (hpad4 : pad4.length = 4) :
    (VecProtoChainOwn block (ab 0 + 28#64) .full (newRcs.map .ofReceiverChain) ∗
      ptsTo (ab 0 + 52#64) .full (leBytes32 1#32) ∗
      ptsTo (ab 0 + 56#64) .full newPub.bytes.toList ∗
      ptsTo (ab 0 + 88#64) .full newPriv.bytes.toList ∗
      ChainKeyAt (ab 0 + 120#64) .full sendCk ∗
      ptsTo (ab 0 + 156#64) .full rk2Bs ∗
      ptsToU64 (ab 0 + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
      ptsToU32 (ab 0 + 196#64) .full prevCtr ∗
      ptsTo (ab 0 + 200#64) .full pad4 ∗
      RustVecU8Own block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey) ⊢
    TripleRatchetOwn block (ab 0 + 28#64) .full
      { tr with ratchet :=
        { tr.ratchet with
          rootKey := bytesToKey32 rk2Bs
          senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
          receiverChains := newRcs
          previousCounter := prevCtr } } := by
  iStart as [hrcs htag hpk hsk hck hrk2 hmfj hpc hpad hpqr hlik hrik]
  dsimp only [TripleRatchetOwn, RatchetStateOwn, OptSenderChainAt, KeyPairAt, PublicKeyAt, PrivateKeyAt, ptsToU32]
  rw [keyToBytes32_bytesToKey32 hrk2,
      ab_add (ab 0) (a := 28) (b := 24) (c := 52) rfl, ab_add (ab 0) (a := 52) (b := 4) (c := 56) rfl,
      ab_add (ab 0) (a := 56) (b := 32) (c := 88) rfl, ab_add (ab 0) (a := 52) (b := 68) (c := 120) rfl,
      ab_add (ab 0) (a := 28) (b := 128) (c := 156) rfl, ab_add (ab 0) (a := 28) (b := 160) (c := 188) rfl,
      ab_add (ab 0) (a := 28) (b := 168) (c := 196) rfl, ab_add (ab 0) (a := 28) (b := 172) (c := 200) rfl,
      ab_add (ab 0) (a := 28) (b := 176) (c := 204) rfl, ab_add (ab 0) (a := 28) (b := 200) (c := 228) rfl,
      ab_add (ab 0) (a := 28) (b := 232) (c := 260) rfl]
  iSplit; · exact ab0_off_bound hab (off := 28) (len := 264) (by omega)
  iSplitR [hpqr hlik hrik]
  · iExists pad4; iSplit; · exact ⟨ab0_off_bound hab (off := 28) (len := 176) (by omega), hpad4⟩
    iSplitL [hrcs]; · iExact hrcs
    iSplitR [hrk2 hmfj hpc hpad]
    · iSplit; · exact ab0_off_bound hab (off := 52) (len := 104) (by omega)
      iSplitL [htag]; · iExact htag
      iSplitR [hck]
      · iSplit; · exact ab0_off_bound hab (off := 56) (len := 64) (by omega)
        iSplitL [hpk]; · iSplit; · exact ab0_off_bound hab (off := 56) (len := 32) (by omega)
                         iExact hpk
        iSplit; · exact ab0_off_bound hab (off := 88) (len := 32) (by omega)
        iExact hsk
      · iExact hck
    · iFrame
  · iFrame

theorem list_take1_drop {α : Type} (l : List α) (k : Nat) (d : α) (hk : k < l.length) :
    (l.drop k).take 1 = [l.getD k d] := by
  rw [List.take_one_drop_eq_of_lt_length hk]; simp [List.getD, List.getElem?_eq_getElem hk]

theorem trunc16_zext32 (x : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 32 x) = x := by bv_omega
theorem zext64_trunc32 (w : BitVec 32) : (BitVec.zeroExtend 64 w).truncate 32 = w := by bv_omega

theorem leBytes16_word16_exact {bs : List (BitVec 8)} (h : bs.length = 2) :
    leBytes16 (word16OfBytesLE bs 0) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at h
  simp only [word16OfBytesLE, leBytes16, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi, decide_true, Bool.true_and, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      show ¬(8 + i < 8) by omega, ↓reduceIte, show 8 + i - 8 = i by omega]

theorem leBytes32_word32_exact {bs : List (BitVec 8)} (h : bs.length = 4) :
    leBytes32 (word32OfBytesLE bs 0) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at h
  simp only [word32OfBytesLE, leBytes32, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi, decide_true, Bool.true_and]
    split_ifs <;> try omega
    all_goals first | rfl | (congr 1; omega)

theorem word64_trunc8 {bs : List (BitVec 8)} (h8 : bs.length = 8) :
    (word64OfBytesLE bs 0).truncate 8 = bs.getD 0 0#8 := by
  rcases bs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    hi, show i < 8 + 8 + 8 + 8 by omega, decide_true, Bool.true_and, ↓reduceIte]

theorem extr64_8_bytes {r3 : List (BitVec 8)} {b22 : BitVec 8} (h8 : r3.length = 8) :
    BitVec.truncate 64 ((BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b22) ++ word64OfBytesLE r3 0) >>> 8) =
      word64OfBytesLE (r3.drop 1 ++ [b22]) 0 := by
  rcases r3 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h8
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append,
    word64OfBytesLE, word32OfBytesLE, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and]
  split_ifs <;> try omega
  all_goals first
    | (congr 1; omega)
    | (simp [show 8 + i - 64 = i - 32 - 8 - 8 - 8 by omega,
         show i - 32 - 8 - 8 - 8 < 64 by omega, show i - 32 - 8 - 8 - 8 < 32 by omega])

theorem ptsTo_split2 {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take n) ∗ ptsTo (p + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  conv_lhs => rw [← List.take_append_drop n bs]
  rw [ptsTo_append (by simp; omega), show (bs.take n).length = n by simp [hn]]

theorem reloc_tripleRatchet_word0 (block : BitVec 64 → Nat → SepProp)
    (tr : TripleRatchet (List (BitVec 8))) (src dst : BitVec 64) (hdst : dst.toNat + 264 ≤ 2 ^ 64) :
    TripleRatchetOwn block src .full tr ⊢
      ∃ₛ (w0 : BitVec 64) (tail256 : List (BitVec 8)),
        ⌜w0 ≠ vecNoneNicheWord ∧ tail256.length = 256⌝ ∗
        ptsToU64 src .full w0 ∗ ptsTo (src + 8#64) .full tail256 ∗
        ((ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail256) -∗ TripleRatchetOwn block dst .full tr) := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn, VecProtoChainOwn]
  iStart as [%_hsrc ⟨%pad, [%hpadP ⟨%cap, %bp, [%hvecP hcap hbp hlen hback]⟩ hsc hrk hmfj hpc hpad]⟩ hpqr hlik hrik]
  rcases hvecP with ⟨_, hle, hcap63, h104, hbnz, hbal, hbbnd⟩
  have hw0_ne : BitVec.ofNat 64 cap ≠ vecNoneNicheWord := by dsimp only [vecNoneNicheWord]; bv_omega
  let chs := tr.ratchet.receiverChains.map ProtoChainData.ofReceiverChain
  let hdr16 := leBytes64 bp ++ leBytes64 (BitVec.ofNat 64 chs.length)
  have hr16 : RelocAt (fun p => ptsTo p .full hdr16) .full 16 := by
    simpa [show hdr16.length = 16 from rfl] using reloc_ptsTo .full hdr16
  have hr_rk : RelocAt (fun p => ptsTo p .full (keyToBytes32 tr.ratchet.rootKey)) .full 32 := by
    simpa [show (keyToBytes32 tr.ratchet.rootKey).length = 32 by simp [keyToBytes32]] using
      reloc_ptsTo .full (keyToBytes32 tr.ratchet.rootKey)
  have hr_mfj : RelocAt (fun p => ptsTo p .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps))) .full 8 := by
    simpa [show (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)).length = 8 from rfl] using
      reloc_ptsTo .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps))
  have hr_pc : RelocAt (fun p => ptsTo p .full (leBytes32 tr.ratchet.previousCounter)) .full 4 := by
    simpa [show (leBytes32 tr.ratchet.previousCounter).length = 4 from rfl] using
      reloc_ptsTo .full (leBytes32 tr.ratchet.previousCounter)
  have hr_pad : RelocAt (fun p => ptsTo p .full pad) .full 4 := by
    simpa [hpadP.2] using reloc_ptsTo .full pad
  have hr256 := reloc_pair hr16
    (reloc_pair (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_optSenderChain .full tr.ratchet.senderChain)
      (reloc_pair hr_rk (reloc_pair hr_mfj (reloc_pair hr_pc
        (reloc_pair hr_pad (reloc_pair (reloc_vecU8 block .full tr.pqrState)
          (reloc_pair (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_publicKey .full tr.localIdentityKey.publicKey)
            (LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.reloc_publicKey .full tr.remoteIdentityKey.publicKey))))))))
    (src + 8#64) (dst + 8#64) (by bv_omega)
  dsimp only at hr256
  have heq_f : ∀ p : BitVec 64,
      (ptsTo (p + 8#64) .full hdr16 ∗
        (OptSenderChainAt ((p + 8#64) + 16#64) .full tr.ratchet.senderChain ∗
          (ptsTo (((p + 8#64) + 16#64) + 104#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
            (ptsTo ((((p + 8#64) + 16#64) + 104#64) + 32#64) .full (leBytes64 (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)) ∗
              (ptsTo (((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) .full (leBytes32 tr.ratchet.previousCounter) ∗
                (ptsTo ((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) .full pad ∗
                  (RustVecU8Own block (((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) .full tr.pqrState ∗
                    (PublicKeyAt ((((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) + 24#64) .full tr.localIdentityKey.publicKey ∗
                      PublicKeyAt (((((((((p + 8#64) + 16#64) + 104#64) + 32#64) + 8#64) + 4#64) + 4#64) + 24#64) + 32#64) .full tr.remoteIdentityKey.publicKey)))))))) =
      (ptsToU64 (p + 8#64) .full bp ∗ ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 chs.length) ∗
        OptSenderChainAt (p + 24#64) .full tr.ratchet.senderChain ∗
        ptsTo (p + 128#64) .full (keyToBytes32 tr.ratchet.rootKey) ∗
        ptsToU64 (p + 160#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (p + 168#64) .full tr.ratchet.previousCounter ∗
        ptsTo (p + 172#64) .full pad ∗ RustVecU8Own block (p + 176#64) .full tr.pqrState ∗
        IdentityKeyAt (p + 200#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (p + 232#64) .full tr.remoteIdentityKey) := by
    intro p; dsimp only [IdentityKeyAt, ptsToU64, ptsToU32, hdr16]
    rw [ptsTo_append (by simp [leBytes64]), show (leBytes64 bp).length = 8 from rfl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [heq_f src, heq_f dst] at hr256; simp only [Nat.reduceAdd] at hr256
  have hr256L := Entails.trans (by simp only [sepConj_assoc]; exact Entails.rfl :
    (((((((((ptsToU64 (src + 8#64) .full bp ∗ ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 chs.length)) ∗
      OptSenderChainAt (src + 24#64) .full tr.ratchet.senderChain) ∗
      ptsTo (src + 128#64) .full (keyToBytes32 tr.ratchet.rootKey)) ∗
      ptsToU64 (src + 160#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps)) ∗
      ptsToU32 (src + 168#64) .full tr.ratchet.previousCounter) ∗
      ptsTo (src + 172#64) .full pad) ∗ RustVecU8Own block (src + 176#64) .full tr.pqrState) ∗
      IdentityKeyAt (src + 200#64) .full tr.localIdentityKey) ∗
      IdentityKeyAt (src + 232#64) .full tr.remoteIdentityKey) ⊢ _) hr256
  iCombine hbp hlen hsc hrk hmfj hpc hpad hpqr hlik hrik as htail
  iDestruct (hr256L) with [htail] as ⟨%raw, [%hraw hsrc256 hwand256]⟩
  iExists (BitVec.ofNat 64 cap), raw
  iSplit; · exact ⟨hw0_ne, hraw⟩
  iSplitL [hcap]; · iExact hcap
  iSplitL [hsrc256]; · iExact hsrc256
  iIntros [hdst0 hdst256]
  iApplyWand hwand256 hdst256 as hd256
  iDestruct hd256 as [hdbp hdlen hdsc hdrk hdmfj hdpc hdpad hdpqr hdlik hdrik]
  iSplit; · exact hdst
  iSplitR [hdpqr hdlik hdrik]
  · iExists pad; iSplit; · exact ⟨by omega, hpadP.2⟩
    iSplitL [hdst0 hdbp hdlen hback]
    · iExists cap, bp; iSplit; · exact ⟨by omega, hle, hcap63, h104, hbnz, hbal, hbbnd⟩
      iFrame
    · iFrame
  · iFrame

theorem unfold_tr_someSc_ab0 (block : BitVec 64 → Nat → SepProp) (b : BitVec 64)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain) (hsc : tr.ratchet.senderChain = some oldSc) :
    TripleRatchetOwn block (b + 28#64) .full tr ⊢
      ∃ₛ pad : List (BitVec 8), ⌜pad.length = 4⌝ ∗
        VecProtoChainOwn block (b + 28#64) .full (tr.ratchet.receiverChains.map .ofReceiverChain) ∗
        ptsTo (b + 52#64) .full (leBytes32 1#32) ∗
        PublicKeyAt (b + 56#64) .full oldSc.ratchetKey.publicKey ∗
        ptsTo (b + 88#64) .full (oldSc.ratchetKey.privateKey.bytes.toList.take 16) ∗
        ptsTo (b + 104#64) .full (oldSc.ratchetKey.privateKey.bytes.toList.drop 16) ∗
        ChainKeyAt (b + 120#64) .full oldSc.chainKey ∗
        ptsTo (b + 156#64) .full ((keyToBytes32 tr.ratchet.rootKey).take 16) ∗
        ptsTo (b + 172#64) .full ((keyToBytes32 tr.ratchet.rootKey).drop 16) ∗
        ptsToU64 (b + 188#64) .full (BitVec.ofNat 64 tr.ratchet.maxForwardJumps) ∗
        ptsToU32 (b + 196#64) .full tr.ratchet.previousCounter ∗
        ptsTo (b + 200#64) .full pad ∗
        RustVecU8Own block (b + 204#64) .full tr.pqrState ∗
        IdentityKeyAt (b + 228#64) .full tr.localIdentityKey ∗
        IdentityKeyAt (b + 260#64) .full tr.remoteIdentityKey := by
  dsimp only [TripleRatchetOwn, RatchetStateOwn]
  iStart as [%_hb264 ⟨%pad, [%hpadP hrcs hosc hrk hmfj hpc hpad]⟩ hpqr hlik hrik]
  rw [hsc]; dsimp only [OptSenderChainAt, KeyPairAt, PrivateKeyAt, ptsToU32]
  iDestruct hosc as [%_hb104 htag [[%_hb64 hpk [%_hb32 hsk]] hck]]
  rw [ab_add b (a := 28) (b := 24) (c := 52), ab_add b (a := 52) (b := 4) (c := 56),
      ab_add b (a := 56) (b := 32) (c := 88), ab_add b (a := 52) (b := 68) (c := 120),
      ab_add b (a := 28) (b := 128) (c := 156), ab_add b (a := 28) (b := 160) (c := 188),
      ab_add b (a := 28) (b := 168) (c := 196), ab_add b (a := 28) (b := 172) (c := 200),
      ab_add b (a := 28) (b := 176) (c := 204), ab_add b (a := 28) (b := 200) (c := 228),
      ab_add b (a := 28) (b := 232) (c := 260)]
  have hsk32 : oldSc.ratchetKey.privateKey.bytes.toList.length = 32 :=
    oldSc.ratchetKey.privateKey.bytes.toList_length
  have hrk32 : (keyToBytes32 tr.ratchet.rootKey).length = 32 := by simp [keyToBytes32]
  rw [ptsTo_split2 (p := b + 88#64) (bs := oldSc.ratchetKey.privateKey.bytes.toList) (n := 16) (by omega) (by omega),
      ptsTo_split2 (p := b + 156#64) (bs := keyToBytes32 tr.ratchet.rootKey) (n := 16) (by omega) (by omega),
      ab_add b (a := 88) (b := 16) (c := 104), ab_add b (a := 156) (b := 16) (c := 172)]
  iExists pad; iSplit; · exact hpadP.2
  iFrame

theorem ptsTo_split_208_16 (p : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
    ptsTo p .full (bs.drop 48) =
      (ptsTo p .full ((bs.drop 48).take 16) ∗
        ptsTo (p + 16#64) .full ((bs.drop 64).take 16) ∗
        ptsTo (p + 32#64) .full ((bs.drop 80).take 16) ∗
        ptsTo (p + 48#64) .full ((bs.drop 96).take 16) ∗
        ptsTo (p + 64#64) .full ((bs.drop 112).take 16) ∗
        ptsTo (p + 80#64) .full ((bs.drop 128).take 16) ∗
        ptsTo (p + 96#64) .full ((bs.drop 144).take 16) ∗
        ptsTo (p + 112#64) .full ((bs.drop 160).take 16) ∗
        ptsTo (p + 128#64) .full ((bs.drop 176).take 16) ∗
        ptsTo (p + 144#64) .full ((bs.drop 192).take 16) ∗
        ptsTo (p + 160#64) .full ((bs.drop 208).take 16) ∗
        ptsTo (p + 176#64) .full ((bs.drop 224).take 16) ∗
        ptsTo (p + 192#64) .full (bs.drop 240)) := by
  have hstep : ∀ k (q : BitVec 64), k + 16 ≤ 256 →
      ptsTo q .full (bs.drop k) =
        (ptsTo q .full ((bs.drop k).take 16) ∗ ptsTo (q + 16#64) .full (bs.drop (k + 16))) := by
    intro k q hk
    rw [ptsTo_split2 (bs := bs.drop k) (n := 16) (by simp [h256]; omega) (by simp [h256]; omega),
        List.drop_drop]
  iterate 12 (rw [hstep _ _ (by omega)]; simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd])

theorem ptsTo_split_208_16_ab0 (b : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
    ptsTo (b + 428#64) .full (bs.drop 48) =
      (ptsTo (b + 428#64) .full ((bs.drop 48).take 16) ∗
        ptsTo (b + 444#64) .full ((bs.drop 64).take 16) ∗
        ptsTo (b + 460#64) .full ((bs.drop 80).take 16) ∗
        ptsTo (b + 476#64) .full ((bs.drop 96).take 16) ∗
        ptsTo (b + 492#64) .full ((bs.drop 112).take 16) ∗
        ptsTo (b + 508#64) .full ((bs.drop 128).take 16) ∗
        ptsTo (b + 524#64) .full ((bs.drop 144).take 16) ∗
        ptsTo (b + 540#64) .full ((bs.drop 160).take 16) ∗
        ptsTo (b + 556#64) .full ((bs.drop 176).take 16) ∗
        ptsTo (b + 572#64) .full ((bs.drop 192).take 16) ∗
        ptsTo (b + 588#64) .full ((bs.drop 208).take 16) ∗
        ptsTo (b + 604#64) .full ((bs.drop 224).take 16) ∗
        ptsTo (b + 620#64) .full (bs.drop 240)) := by
  rw [ptsTo_split_208_16 (b + 428#64) bs h256]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsTo_join_256_16L_w128_ab0 (b : BitVec 64) (bs : List (BitVec 8)) (h256 : bs.length = 256) :
    (((((((((((((((ptsTo (b + 36#64) .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
      ptsTo (b + 52#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0))) ∗
      ptsTo (b + 68#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0))) ∗
      ptsTo (b + 84#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0))) ∗
      ptsTo (b + 100#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0))) ∗
      ptsTo (b + 116#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0))) ∗
      ptsTo (b + 132#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0))) ∗
      ptsTo (b + 148#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0))) ∗
      ptsTo (b + 164#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0))) ∗
      ptsTo (b + 180#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 144).take 16) 0))) ∗
      ptsTo (b + 196#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 160).take 16) 0))) ∗
      ptsTo (b + 212#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 176).take 16) 0))) ∗
      ptsTo (b + 228#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 192).take 16) 0))) ∗
      ptsTo (b + 244#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 208).take 16) 0))) ∗
      ptsTo (b + 260#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 224).take 16) 0))) ∗
      ptsTo (b + 276#64) .full (leBytes128 (word128OfBytesLE (bs.drop 240) 0))) ⊢
      ptsTo (b + 36#64) .full bs :=
  Entails.of_eq (by
    have hcl : ∀ k, k + 16 ≤ 256 → ((bs.drop k).take 16).length = 16 := fun k hk => by simp [h256]; omega
    rw [leBytes128_word128_exact (by simp [h256] : (bs.take 16).length = 16),
        leBytes128_word128_exact (hcl 16 (by decide)), leBytes128_word128_exact (hcl 32 (by decide)),
        leBytes128_word128_exact (hcl 48 (by decide)), leBytes128_word128_exact (hcl 64 (by decide)),
        leBytes128_word128_exact (hcl 80 (by decide)), leBytes128_word128_exact (hcl 96 (by decide)),
        leBytes128_word128_exact (hcl 112 (by decide)), leBytes128_word128_exact (hcl 128 (by decide)),
        leBytes128_word128_exact (hcl 144 (by decide)), leBytes128_word128_exact (hcl 160 (by decide)),
        leBytes128_word128_exact (hcl 176 (by decide)), leBytes128_word128_exact (hcl 192 (by decide)),
        leBytes128_word128_exact (hcl 208 (by decide)), leBytes128_word128_exact (hcl 224 (by decide)),
        leBytes128_word128_exact (by simp [h256] : (bs.drop 240).length = 16)]
    simp only [sepConj_assoc]; symm
    rw [ptsTo_split2 (bs := bs) (n := 16) (by omega) (by omega),
        ptsTo_split2 (bs := bs.drop 16) (n := 16) (by simp [h256]) (by simp [h256]),
        ptsTo_split2 (bs := (bs.drop 16).drop 16) (n := 16) (by simp [h256]) (by simp [h256])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]
    rw [ptsTo_split_208_16 (b + 84#64) bs h256]
    simp only [BitVec.add_assoc, BitVec.reduceAdd])

theorem td_wpOps_append {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} (ops1 ops2 : List VDec.IR.Op) {env : List VDec.IR.Val}
    {K : List VDec.IR.Val → SepProp} :
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ops1 env
      (fun env' => VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ops2 env' K) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (ops1 ++ ops2) env K := by
  induction ops1 generalizing env with
  | nil =>
    dsimp only [List.nil_append, VDec.V2.wpOpsG, VDec.V2.wpModalG]
    iStart as h
    iSpecialize h with (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ops2 env K)
    iApply h
    iSplit
    · exact ⟨AtomSep.IPM.ElimBupd.elim_bupd, fun addr len P hP => AtomSep.IPM.ElimUninit.elim_uninit addr len P hP⟩
    · iIntros x; iExact x
  | cons _ _ ih =>
    dsimp only [List.cons_append, VDec.V2.wpOpsG]
    exact VDec.V2.wpOpG_mono (A := VDec.V2.arm64V2Arch) (fun _ => ih)

def blk9_ops_a : List VDec.IR.Op := cliHandshakeTryDecrypt_ir_9.ops.take 40
def blk9_ops_b : List VDec.IR.Op := (cliHandshakeTryDecrypt_ir_9.ops.drop 40).take 50
def blk9_ops_c : List VDec.IR.Op := cliHandshakeTryDecrypt_ir_9.ops.drop 90

theorem blk9_ops_split :
    cliHandshakeTryDecrypt_ir_9.ops = blk9_ops_a ++ (blk9_ops_b ++ blk9_ops_c) := by
  decide +kernel

abbrev blk9_env1 (ab0 w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (c3 c12 c13 c14 c15 : BitVec 128) : List VDec.IR.Val :=
  [.i64 (ab0 + BitVec.ofNat 64 (28 + 232)), .i64 232#64, .i64 (ab0 + 28#64), .v128 c15,
   .i64 (ab0 + BitVec.ofNat 64 (372 + 248)), .i64 248#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 216)), .i64 216#64, .i64 (ab0 + 28#64),
   .i64 (smPtr + 56#64), .i64 56#64, .v128 c14,
   .i64 (ab0 + BitVec.ofNat 64 (372 + 232)), .i64 232#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 200)), .i64 200#64, .i64 (ab0 + 28#64),
   .i64 smPtr, .i64 0#64, .v128 c3,
   .i64 (ab0 + BitVec.ofNat 64 (372 + 56)), .i64 56#64, .i64 (ab0 + 372#64),
   .i64 senderPtr, .i64 (ab0 + 20#64), .v128 c13,
   .i64 (ab0 + BitVec.ofNat 64 (372 + 216)), .i64 216#64, .i64 (ab0 + 372#64),
   .v128 c12, .i64 (ab0 + BitVec.ofNat 64 (372 + 200)), .i64 200#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + 28#64), .i64 statePtr, .i64 sretPtr, .i64 msgType32, .i64 receiverPtr,
   .i64 sessType32, .i64 smPtr, .i64 w0]

abbrev blk9_env2 (ab0 w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (c3 c4 c5 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 128) (smCnt : BitVec 32) : List VDec.IR.Val :=
  [.i64 (ab0 + 100#64), .i32 smCnt, .i64 (smPtr + 104#64), .i64 104#64, .i64 (ab0 + 644#64),
   .v128 c5, .i64 (ab0 + BitVec.ofNat 64 (372 + 88)), .i64 88#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 184)), .i64 184#64, .i64 (ab0 + 28#64),
   .v128 c4, .i64 (ab0 + BitVec.ofNat 64 (372 + 72)), .i64 72#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 168)), .i64 168#64, .i64 (ab0 + 28#64),
   .v128 c11, .i64 (ab0 + BitVec.ofNat 64 (372 + 184)), .i64 184#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 152)), .i64 152#64, .i64 (ab0 + 28#64),
   .v128 c10, .i64 (ab0 + BitVec.ofNat 64 (372 + 168)), .i64 168#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 136)), .i64 136#64, .i64 (ab0 + 28#64),
   .v128 c9, .i64 (ab0 + BitVec.ofNat 64 (372 + 152)), .i64 152#64, .i64 (ab0 + 372#64),
   .i64 (ab0 + BitVec.ofNat 64 (28 + 248)), .i64 248#64, .i64 (ab0 + 28#64),
   .v128 c8, .i64 (ab0 + BitVec.ofNat 64 (372 + 136)), .i64 136#64, .i64 (ab0 + 372#64)] ++
  blk9_env1 ab0 w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr c3 c12 c13 c14 c15

theorem ptsTo_split_1_30_1 (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsTo p .full [bs.getD 0 0#8] ∗ ptsTo (p + 1#64) .full ((bs.drop 1).take 30) ∗
        ptsTo (p + 31#64) .full [bs.getD 31 0#8]) := by
  rw [ptsTo_split2 (bs := bs) (n := 1) (by omega) (by omega),
      ptsTo_split2 (bs := bs.drop 1) (n := 30) (by simp [h32]) (by simp [h32])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  have h0 : bs.take 1 = [bs.getD 0 0#8] := by simpa using list_take1_drop bs 0 0#8 (by omega)
  have h31 : bs.drop 31 = [bs.getD 31 0#8] := by
    rw [← List.take_of_length_le (show (bs.drop 31).length ≤ 1 by simp [h32])]
    exact list_take1_drop bs 31 0#8 (by omega)
  rw [h0, h31]

theorem and32_0xf8_clamp (b : BitVec 8) :
    (BitVec.zeroExtend 32 b &&& 0xf8#32).truncate 8 = b &&& 0xf8#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem bfm32_0_5_clamp (b : BitVec 8) :
    (Arm64.evalBitfield .W32 .BFM ((0x40#32).zeroExtend 64)
        ((BitVec.zeroExtend 32 b).zeroExtend 64) 0 5).truncate 8 =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Arm64.evalBitfield]

theorem clampScalar_merge_1_30_1 (p : BitVec 64) (raw : List (BitVec 8)) (h32 : raw.length = 32) :
    ((ptsTo p .full [raw.getD 0 0#8 &&& 0xf8#8] ∗
      ptsTo (p + 1#64) .full ((raw.drop 1).take 30)) ∗
      ptsTo (p + 31#64) .full [(raw.getD 31 0#8 &&& 0x7f#8) ||| 0x40#8]) =
    ptsTo p .full (clampScalar ⟨raw, h32⟩).toList := by
  rw [ptsTo_join_step (by simp) (by simp [h32]), ptsTo_join_step (by simp [h32]) (by simp [h32])]
  congr 1
  apply List.ext_getElem (by simp [h32, (clampScalar ⟨raw, h32⟩).toList_length])
  intro i hi1 hi2
  have hi32 : i < 32 := by simp [(clampScalar ⟨raw, h32⟩).toList_length] at hi2; exact hi2
  unfold clampScalar
  simp only [List.Vector.toList_set, List.Vector.get, List.getElem_append, List.length_append,
    List.length_cons, List.length_nil, List.length_take, List.length_drop, h32, List.getElem_set]
  by_cases h0 : i = 0
  · subst h0; simp [List.getD, h32, List.Vector.set, List.Vector.toList]
  · by_cases h31 : i = 31
    · subst h31; simp [List.getD, h32]
    · simp only [show ¬(i < 1) by omega, show i < 0 + 1 + min 30 (32 - 1) by omega,
        ↓reduceDIte, List.getElem_take, List.getElem_drop, show 1 + (i - 1) = i by omega,
        List.Vector.set, List.Vector.toList, List.getElem_set]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem prevCtr_csinc_eq (idx : BitVec 32) :
    idx - (if Arm64.ConditionHolds .EQ (AtomSep.subPState idx 0#32) then 0#32 else 0#32 + 1#32) =
      (if idx == 0#32 then 0#32 else idx - 1#32) := by
  by_cases hz : idx = 0#32
  · subst hz; decide
  · have hf : Arm64.ConditionHolds .EQ (AtomSep.subPState idx 0#32) = false := by
      simp [Arm64.ConditionHolds, AtomSep.subPState, AtomSep.AddWithCarry]; bv_omega
    rw [hf, beq_eq_false_iff_ne.mpr hz]; simp

theorem coinsDraw_32_eq {tape : List (BitVec 8)} (h32 : 32 ≤ tape.length) :
    (coinsDraw tape 32).1 = tape.take 32 ∧ min tape.length 32 = 32 := by
  have hm : min tape.length 32 = 32 := Nat.min_eq_right h32
  refine ⟨?_, hm⟩; dsimp only [coinsDraw]; rw [hm, Nat.sub_self, List.replicate, List.append_nil]

theorem split_rk32_at (p : BitVec 64) (rk : List (BitVec 8)) (hrk : rk.length = 32) :
    ptsTo p .full rk ⊢
      ptsTo p .full (leBytes32 (word32OfBytesLE (rk.take 4) 0)) ∗
      ptsTo (p + 4#64) .full (leBytes64 (word64OfBytesLE ((rk.drop 4).take 8) 0)) ∗
      ptsTo (p + 12#64) .full ((rk.drop 12).take 16) ∗
      ptsTo (p + 28#64) .full (leBytes32 (word32OfBytesLE (rk.drop 28) 0)) :=
  Entails.of_eq (by
    rw [leBytes32_word32_exact (by simp [hrk]), leBytes64_word64_exact (by simp [hrk]),
        leBytes32_word32_exact (by simp [hrk]),
        ptsTo_split2 (bs := rk) (n := 4) (by omega) (by omega),
        ptsTo_split2 (bs := rk.drop 4) (n := 8) (by simp [hrk]) (by simp [hrk]),
        ptsTo_split2 (bs := (rk.drop 4).drop 8) (n := 16) (by simp [hrk]) (by simp [hrk])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd])

theorem join_rk32_at (p : BitVec 64) (rk : List (BitVec 8)) (hrk : rk.length = 32) :
    (((ptsTo p .full (leBytes32 (word32OfBytesLE (rk.take 4) 0)) ∗
       ptsTo (p + 4#64) .full (leBytes64 (word64OfBytesLE ((rk.drop 4).take 8) 0))) ∗
      ptsTo (p + 12#64) .full ((rk.drop 12).take 16)) ∗
     ptsTo (p + 28#64) .full (leBytes32 (word32OfBytesLE (rk.drop 28) 0))) ⊢
    ptsTo p .full rk :=
  Entails.of_eq (by
    rw [leBytes32_word32_exact (by simp [hrk]), leBytes64_word64_exact (by simp [hrk]),
        leBytes32_word32_exact (by simp [hrk]),
        ptsTo_join_step (by simp [hrk]) (by simp [hrk]),
        ptsTo_join_step (by simp [hrk]) (by simp [hrk]),
        ptsTo_join_step (by simp [hrk]) (by simp [hrk])]
    congr 1
    rw [List.append_assoc, List.append_assoc,
        show rk.drop 28 = (rk.drop 12).drop 16 by rw [List.drop_drop], List.take_append_drop,
        show rk.drop 12 = (rk.drop 4).drop 8 by rw [List.drop_drop], List.take_append_drop,
        List.take_append_drop])

theorem split_ck36_at (p : BitVec 64) (ck : ChainKey) :
    (ptsTo p .full (keyToBytes32 ck.key) ∗ ptsTo (p + 32#64) .full (leBytes32 ck.index)) ⊢
      ptsTo p .full ((keyToBytes32 ck.key).take 16) ∗
      ptsTo (p + 16#64) .full (leBytes32 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0)) ∗
      ptsTo (p + 20#64) .full (((keyToBytes32 ck.key).drop 20) ++ leBytes32 ck.index) :=
  Entails.of_eq (by
    have hk32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
    rw [leBytes32_word32_exact (by simp [hk32]),
        ptsTo_split2 (bs := keyToBytes32 ck.key) (n := 16) (by omega) (by omega),
        ptsTo_split2 (bs := (keyToBytes32 ck.key).drop 16) (n := 4) (by simp [hk32]) (by simp [hk32]),
        ptsTo_append (addr := p + 20#64) (by simp [hk32, leBytes32]),
        show ((keyToBytes32 ck.key).drop 20).length = 12 by simp [hk32]]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc])

theorem pack_ck36_at (p : BitVec 64) (ck : ChainKey) (hb : p.toNat + 36 ≤ 2 ^ 64) :
    ((ptsTo p .full ((keyToBytes32 ck.key).take 16) ∗
      ptsTo (p + 16#64) .full (leBytes32 (word32OfBytesLE (((keyToBytes32 ck.key).drop 16).take 4) 0))) ∗
     ptsTo (p + 20#64) .full (((keyToBytes32 ck.key).drop 20) ++ leBytes32 ck.index)) ⊢
    ChainKeyAt p .full ck := by
  have hk32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  dsimp only [ChainKeyAt, ptsToU32]
  refine pure_sepConj_intro_left hb (Entails.of_eq (by
    rw [leBytes32_word32_exact (by simp [hk32]),
        ptsTo_append (addr := p + 20#64) (by simp [hk32, leBytes32]),
        show ((keyToBytes32 ck.key).drop 20).length = 12 by simp [hk32],
        show (p + 20#64) + 12#64 = p + 32#64 by bv_omega, ← sepConj_assoc,
        ptsTo_join_step (by simp [hk32]) (by simp [hk32]),
        ptsTo_join_step (by simp [hk32]) (by simp [hk32])]
    rw [List.append_assoc,
        show (keyToBytes32 ck.key).drop 20 = ((keyToBytes32 ck.key).drop 16).drop 4 by rw [List.drop_drop],
        List.take_append_drop, List.take_append_drop]))

def IndepReloc (P : BitVec 64 → SepProp) (n : Nat) : Prop :=
  ∀ src : BitVec 64, P src ⊢ ∃ₛ (bs : List (BitVec 8)) (B : SepProp),
    ⌜bs.length = n ∧ ∀ dst : BitVec 64, dst.toNat + n ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ B ⊢ P dst)⌝ ∗
    ptsTo src .full bs ∗ B

theorem ireloc_ptsTo (bs : List (BitVec 8)) : IndepReloc (fun p => ptsTo p .full bs) bs.length := by
  intro src; iStart as h; iExists bs, emp
  iSplit; · exact ⟨rfl, fun _ _ => by rw [sepConj_emp]; exact Entails.rfl⟩
  iFrame

theorem ireloc_congr {n : Nat} {P Q : BitVec 64 → SepProp} (heq : ∀ p, P p = Q p) (h : IndepReloc P n) :
    IndepReloc Q n := by
  intro src; rw [← heq src]
  iStart as hp; iDestruct (h src) with [hp] as ⟨%bs, %B, [%hP hsrc hB]⟩
  iExists bs, B; iSplit; · exact ⟨hP.1, fun dst hd => heq dst ▸ hP.2 dst hd⟩
  iFrame

theorem ireloc_pure {n : Nat} {P : BitVec 64 → SepProp} (h : IndepReloc P n) :
    IndepReloc (fun p => ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ P p) n := by
  intro src; dsimp only; iStart as [%_h hp]
  iDestruct (h src) with [hp] as ⟨%bs, %B, [%hP hsrc hB]⟩
  iExists bs, B; iSplit; · exact ⟨hP.1, fun dst hd => pure_sepConj_intro_left hd (hP.2 dst hd)⟩
  iFrame

theorem ireloc_exists {α : Sort _} {n : Nat} {F : α → BitVec 64 → SepProp} (h : ∀ x, IndepReloc (F x) n) :
    IndepReloc (fun p => ∃ₛ x, F x p) n := by
  intro src; dsimp only; iStart as ⟨%x, hx⟩
  iDestruct (h x src) with [hx] as ⟨%bs, %B, [%hP hsrc hB]⟩
  iExists bs, B
  iSplit; · exact ⟨hP.1, fun dst hd => Entails.trans (hP.2 dst hd) (sepExists_intro (fun y => F y dst) x)⟩
  iFrame

theorem ireloc_pair {n1 n2 : Nat} {P1 P2 : BitVec 64 → SepProp} (hsum : n1 + n2 ≤ 2 ^ 64)
    (h1 : IndepReloc P1 n1) (h2 : IndepReloc P2 n2) :
    IndepReloc (fun p => P1 p ∗ P2 (p + BitVec.ofNat 64 n1)) (n1 + n2) := by
  intro src; dsimp only; iStart as [hp1 hp2]
  iDestruct (h1 src) with [hp1] as ⟨%bs1, %B1, [%hP1 hs1 hB1]⟩
  iDestruct (h2 (src + BitVec.ofNat 64 n1)) with [hp2] as ⟨%bs2, %B2, [%hP2 hs2 hB2]⟩
  rcases hP1 with ⟨hl1, hr1⟩; rcases hP2 with ⟨hl2, hr2⟩
  have hsum_eq : ∀ p : BitVec 64,
      (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 n1) .full bs2) = ptsTo p .full (bs1 ++ bs2) := fun p => by
    have ha := (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)).symm
    rwa [hl1] at ha
  iCombine hs1 hs2 as hs12; iDestruct (Entails.of_eq (hsum_eq src)) with [hs12] as hs12
  iExists (bs1 ++ bs2), (B1 ∗ B2)
  iSplit
  · refine ⟨by simp [hl1, hl2], fun dst hd => ?_⟩
    have hdst2 : (dst + BitVec.ofNat 64 n1).toNat + n2 ≤ 2 ^ 64 := by
      by_cases hn2 : n2 = 0
      · subst hn2; simp only [Nat.add_zero]; exact Nat.le_of_lt (dst + BitVec.ofNat 64 n1).isLt
      · rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [← hsum_eq dst]; iStart as [[hd1 hd2] [hb1 hb2]]
    iCombine hd1 hb1 as h1in; iDestruct (hr1 dst (by omega)) with [h1in] as h1out
    iCombine hd2 hb2 as h2in; iDestruct (hr2 _ hdst2) with [h2in] as h2out
    iFrame
  · iFrame

theorem ireloc_hdr24 (w0 w1 w2 : BitVec 64) :
    IndepReloc (fun p => ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) 24 := by
  have hl : ∀ w, (leBytes64 w).length = 8 := fun _ => by simp
  have hp := ireloc_pair (by simp)
    (ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 w0)) (ireloc_ptsTo (leBytes64 w1)))
    (ireloc_ptsTo (leBytes64 w2))
  refine ireloc_congr (fun p => ?_) hp; rw [hl, hl]; exact sepConj_assoc _ _ _

private theorem ireloc_vecHdr24 (w0 w1 w2 : BitVec 64) (φ : Prop) (H : SepProp) :
    IndepReloc (fun p => ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ φ⌝ ∗
      ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗ H) 24 := by
  intro src; dsimp only; iStart as [%hP h0 h1 h2 hH]
  iCombine h1 h2 as h12; iCombine h0 h12 as hhdr
  iDestruct (ireloc_hdr24 w0 w1 w2 src) with [hhdr] as ⟨%raw, %B, [%hR hsrc hB]⟩
  iExists raw, (B ∗ H)
  iSplit
  · refine ⟨hR.1, fun dst hd => ?_⟩
    iStart as [hdst [hb hh]]
    have hR2 := hR.2 dst hd; dsimp only at hR2
    iCombine hdst hb as hin; iDestruct (hR2) with [hin] as [h0 h1 h2]
    iSplit; · exact ⟨hd, hP.2⟩
    iFrame
  · iFrame

theorem ireloc_vecU8 (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    IndepReloc (fun p => RustVecU8Own block p .full bs) 24 :=
  ireloc_exists fun _ => ireloc_exists fun _ => ireloc_vecHdr24 _ _ _ _ _

theorem ireloc_vecMk (block : BitVec 64 → Nat → SepProp) (mks : List ProtoMessageKeyData) :
    IndepReloc (fun p => VecProtoMessageKeyOwn block p .full mks) 24 :=
  ireloc_exists fun _ => ireloc_exists fun _ => ireloc_vecHdr24 _ _ _ _ _

theorem ireloc_optChainKey (block : BitVec 64 → Nat → SepProp) (opt : Option ProtoChainKeyData) :
    IndepReloc (fun p => OptProtoChainKeyOwn block p .full opt) 32 := by
  cases opt with
  | none =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun tail => fun src => ?_
    iStart as [%hP hw ht]
    have h := ireloc_pair (by simp) (ireloc_ptsTo (leBytes64 vecNoneNicheWord))
      (hP.2 ▸ ireloc_ptsTo tail : IndepReloc (fun q => ptsTo q .full tail) 24) src
    dsimp only at h; iCombine hw ht as hpair
    iDestruct (h) with [hpair] as ⟨%raw, %B, [%hR hsrc hB]⟩
    iExists raw, B
    iSplit; · exact ⟨hR.1, fun dst hd => pure_sepConj_intro_left ⟨hd, hP.2⟩ (hR.2 dst hd)⟩
    iFrame
  | some ck =>
    dsimp only [OptProtoChainKeyOwn]; refine ireloc_exists fun pad => fun src => ?_
    iStart as [%hP hv hi hp]
    have h32 := ireloc_pair (by simp) (ireloc_vecU8 block ck.key)
      (ireloc_pair (by simp) (ireloc_ptsTo (leBytes32 ck.index))
        (hP.2 ▸ ireloc_ptsTo pad : IndepReloc (fun q => ptsTo q .full pad) 4)) src
    dsimp only at h32
    have heq : ∀ p, (RustVecU8Own block p .full ck.key ∗ ptsToU32 (p + 24#64) .full ck.index ∗
        ptsTo (p + 28#64) .full pad) =
        (RustVecU8Own block p .full ck.key ∗ ptsTo (p + 24#64) .full (leBytes32 ck.index) ∗
          ptsTo ((p + 24#64) + 4#64) .full pad) := fun p => by
      rw [show (p + 24#64) + 4#64 = p + 28#64 by bv_omega]; rfl
    iCombine hi hp as hip; iCombine hv hip as hin
    iDestruct (Entails.of_eq (heq src)) with [hin] as hin
    iDestruct (h32) with [hin] as ⟨%raw, %B, [%hR hsrc hB]⟩
    iExists raw, B
    iSplit; · exact ⟨hR.1, fun dst hd =>
      pure_sepConj_intro_left ⟨hd, hP.2⟩ (Entails.trans (hR.2 dst hd) (Entails.of_eq (heq dst).symm))⟩
    iFrame

theorem ireloc_protoChain (block : BitVec 64 → Nat → SepProp) (ch : ProtoChainData) :
    IndepReloc (fun p => ProtoChainOwn block p .full ch) 104 := by
  dsimp only [ProtoChainOwn]
  have h104 := ireloc_pure (ireloc_pair (by decide)
    (ireloc_pair (by decide) (ireloc_pair (by decide)
      (ireloc_vecU8 block ch.senderRatchetKey) (ireloc_vecU8 block ch.senderRatchetKeyPrivate))
      (ireloc_vecMk block ch.messageKeys)) (ireloc_optChainKey block ch.chainKey))
  refine ireloc_congr (fun p => ?_) h104; simp only [Nat.reduceAdd, sepConj_assoc]

theorem ireloc_protoChainSlice (block : BitVec 64 → Nat → SepProp)
    (chs : List ProtoChainData) (hbnd : 104 * chs.length ≤ 2 ^ 64) :
    IndepReloc (fun p => ProtoChainSliceOwn block p .full chs) (104 * chs.length) := by
  induction chs with
  | nil =>
    intro src; dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero]
    iStart; iExists [], emp
    iSplit; · exact ⟨rfl, fun _ _ => by rw [ptsTo_nil, emp_sepConj]; exact Entails.rfl⟩
    rw [ptsTo_nil]; iFrame
  | cons ch rest ih =>
    simp only [List.length_cons] at hbnd ⊢
    rw [show 104 * (rest.length + 1) = 104 + 104 * rest.length by omega]
    exact ireloc_pair (by omega) (ireloc_protoChain block ch) (ih (by omega))

theorem protoChainSlice_append_singleton (block : BitVec 64 → Nat → SepProp)
    (chs : List ProtoChainData) (basePtr : BitVec 64) (ch : ProtoChainData)
    (hlen : 104 * (chs.length + 1) < 2 ^ 64) :
    (ProtoChainSliceOwn block basePtr .full chs ∗
      ProtoChainOwn block (basePtr + BitVec.ofNat 64 (104 * chs.length)) .full ch) ⊢
    ProtoChainSliceOwn block basePtr .full (chs ++ [ch]) := by
  induction chs generalizing basePtr with
  | nil =>
    dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero, List.nil_append]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, emp_sepConj, sepConj_emp]; exact Entails.rfl
  | cons c rest ih =>
    simp only [List.length_cons, List.cons_append, ProtoChainSliceOwn] at hlen ⊢
    have haddr : basePtr + BitVec.ofNat 64 (104 * (rest.length + 1)) =
        (basePtr + 104#64) + BitVec.ofNat 64 (104 * rest.length) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ofNat64_toNat (by omega), show (104#64 : BitVec 64).toNat = 104 from rfl,
          ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [haddr, sepConj_assoc]; exact sepConj_mono_right _ (ih (basePtr + 104#64) (by omega))

theorem vec_backing_split_ptsTo {block : BitVec 64 → Nat → SepProp}
    {buf : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} (hle : bs.length ≤ cap) :
    (if cap = 0 then emp
      else ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) =
    (ptsTo buf .full bs ∗
      if cap = 0 then emp
      else ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block buf cap) := by
  by_cases h0 : cap = 0
  · subst h0; have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, ptsTo_nil]; simp
  · simp [h0]

theorem reloc_optVecU8 (block : BitVec 64 → Nat → SepProp) (opt : Option (List (BitVec 8))) :
    RelocAt (fun p => OptVecU8Own block p .full opt) .full 24 := by
  cases opt with
  | none =>
    intro src dst hdst; dsimp only [OptVecU8Own]
    refine sepExists_elim fun t16 => pure_sepConj_elim_left fun ⟨_, ht16⟩ => ?_
    have hr := reloc_pair (reloc_ptsTo .full (leBytes64 vecNoneNicheWord)) (reloc_ptsTo .full t16)
      src dst (by simp [leBytes64, ht16]; omega)
    dsimp only at hr; rw [show (leBytes64 vecNoneNicheWord).length = 8 from rfl] at hr
    refine Entails.trans (by dsimp only [ptsToU64]; exact Entails.rfl)
      (Entails.trans hr (sepExists_mono fun _ => ?_))
    rw [show 8 + t16.length = 24 by omega]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans (sepImp_mp _ _) (Entails.trans ?_ (sepExists_intro _ t16))
    refine pure_sepConj_intro_left ⟨hdst, ht16⟩ ?_; dsimp only [ptsToU64]; exact Entails.rfl
  | some bs => exact reloc_vecU8 block .full bs

theorem reclaim_tr_from_parts (block : BitVec 64 → Nat → SepProp) (ab : AllocaId → BitVec 64)
    (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) :
    (((RatchetStateOwn block (ab 0 + 28#64) .full rs2 ∗
       RustVecU8Own block (ab 0 + 204#64) .full tr.pqrState) ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey) ∗
     IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey) ⊢
      |==> (VecProtoChainOwn block (ab 0 + 28#64) .full (rs2.receiverChains.map .ofReceiverChain) ∗
        ptsToUninit (ab 0 + 52#64) 152 ∗ RustVecU8Own block (ab 0 + 204#64) .full tr.pqrState ∗
        ptsToUninit (ab 0 + 228#64) 64) := by
  refine Entails.trans ?_ (reclaim_tr_to_err_slots block ab { tr with ratchet := rs2 })
  dsimp only [TripleRatchetOwn]
  refine pure_sepConj_intro_left (ab0_off_bound hab (off := 28) (len := 264) (by omega)) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

theorem pack_rustVecU8_at (block : BitVec 64 → Nat → SepProp)
    (p bp : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hbnz : bp ≠ 0#64) (hbbnd : cap ≠ 0 → bp.toNat + cap ≤ 2 ^ 64) :
    (((ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗ ptsTo (p + 8#64) .full (leBytes64 bp)) ∗
      ptsTo (p + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length))) ∗
     (if cap = 0 then emp else ptsTo bp .full bs ∗
       ptsToUninit (bp + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bp cap)) ⊢
      RustVecU8Own block p .full bs := by
  iStart as [[[h0 h1] h2] hback]
  dsimp only [RustVecU8Own, ptsToU64]; iExists cap, bp
  iSplit; · exact ⟨hp24, hle, hc63, hbnz, if hc : cap = 0 then hc ▸ Nat.le_of_lt bp.isLt else hbbnd hc⟩
  iFrame

theorem spe_macFail_wand (block : BitVec 64 → Nat → SepProp)
    (src sretPtr : BitVec 64) (strBs tail16 : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (ht16 : tail16.length = 16) :
    (RustVecU8Own block src .full strBs ∗ ptsTo (src + 24#64) .full tail16) ⊢
      ∃ₛ tail40 : List (BitVec 8), ⌜tail40.length = 40⌝ ∗ ptsTo src .full tail40 ∗
        ((ptsToU64 sretPtr .full (speTagBaseWord + 24#64) ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
          MacFailSpeOwn block sretPtr) := by
  have hr := reloc_vecU8 block .full strBs src (sretPtr + 8#64) (by bv_omega)
  refine Entails.trans (sepConj_mono_left _ hr) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun v24 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hv24 => ?_
  refine Entails.trans ?_ (sepExists_intro _ (v24 ++ tail16))
  refine pure_sepConj_intro_left (by simp [hv24, ht16]) ?_
  have hj_src : (ptsTo src .full v24 ∗ ptsTo (src + 24#64) .full tail16) = ptsTo src .full (v24 ++ tail16) :=
    ptsTo_join_step (by rw [hv24]) (by omega)
  refine Entails.trans (by rw [← hj_src]; sep_perm : _ ⊢ ptsTo src .full (v24 ++ tail16) ∗
    (ptsTo (sretPtr + 8#64) .full v24 -∗ RustVecU8Own block (sretPtr + 8#64) .full strBs)) ?_
  refine sepConj_mono_right _ (sepImp_intro ?_)
  have hj_dst : ptsTo (sretPtr + 8#64) .full (v24 ++ tail16) =
      (ptsTo (sretPtr + 8#64) .full v24 ∗ ptsTo (sretPtr + 32#64) .full tail16) :=
    (ptsTo_join_step (q := sretPtr + 32#64) (by rw [hv24]; bv_omega) (by omega)).symm
  rw [hj_dst]; dsimp only [MacFailSpeOwn]
  refine Entails.trans ?_ (sepExists_intro _ strBs)
  refine Entails.trans ?_ (sepExists_intro _ tail16)
  dsimp only [SignalProtocolErrorValOwn]
  refine pure_sepConj_intro_left ⟨hsret48, by decide, ht16⟩ ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 sretPtr .full (speTagBaseWord + 24#64) ∗
    ((ptsTo (sretPtr + 8#64) .full v24 -∗ RustVecU8Own block (sretPtr + 8#64) .full strBs) ∗
      ptsTo (sretPtr + 8#64) .full v24) ∗ ptsTo (sretPtr + 32#64) .full tail16) ?_
  exact sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mp _ _))

/-! ## 4. Pure `blk 9` Micro-Op Chunks & Epilogue Blocks (`MacFailSpeOwn`) -/

section Blk9Ops
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
variable {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
variable (ab : AllocaId → BitVec 64)

private theorem td_blk9_part1 (w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (b3 b12 b13 b14 b15 : List (BitVec 8))
    (h3 : b3.length = 16) (h12 : b12.length = 16) (h13 : b13.length = 16)
    (h14 : b14.length = 16) (h15 : b15.length = 16) {K : List VDec.IR.Val → SepProp} :
    (ptsTo (ab 0 + 20#64) .full (leBytes64 senderPtr) ∗
      ptsToUninit (ab 0 + 28#64) 8 ∗ ptsToUninit (ab 0 + 228#64) 16 ∗
      ptsToUninit (ab 0 + 244#64) 16 ∗ ptsToUninit (ab 0 + 260#64) 16 ∗
      ptsTo (ab 0 + 428#64) .full b3 ∗ ptsTo (ab 0 + 572#64) .full b12 ∗
      ptsTo (ab 0 + 588#64) .full b13 ∗ ptsTo (ab 0 + 604#64) .full b14 ∗
      ptsTo (ab 0 + 620#64) .full b15 ∗
      ((ptsTo (ab 0 + 20#64) .full (leBytes64 senderPtr) ∗
        ptsTo (ab 0 + 28#64) .full (leBytes64 w0) ∗
        ptsTo (ab 0 + 228#64) .full (leBytes128 (word128OfBytesLE b12 0)) ∗
        ptsTo (ab 0 + 244#64) .full (leBytes128 (word128OfBytesLE b13 0)) ∗
        ptsTo (ab 0 + 260#64) .full (leBytes128 (word128OfBytesLE b14 0)) ∗
        ptsTo (ab 0 + 428#64) .full b3 ∗ ptsTo (ab 0 + 572#64) .full b12 ∗
        ptsTo (ab 0 + 588#64) .full b13 ∗ ptsTo (ab 0 + 604#64) .full b14 ∗
        ptsTo (ab 0 + 620#64) .full b15) -∗
       K (blk9_env1 (ab 0) w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr
         (word128OfBytesLE b3 0) (word128OfBytesLE b12 0) (word128OfBytesLE b13 0)
         (word128OfBytesLE b14 0) (word128OfBytesLE b15 0)))) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit (tdCfg pl m pops) ab blk9_ops_a
      [.i64 statePtr, .i64 sretPtr, .i64 msgType32, .i64 receiverPtr, .i64 sessType32, .i64 smPtr, .i64 w0] K := by
  iStart as [hsender hd28 hd228 hd244 hd260 hc3p hc12p hc13p hc14p hc15p hK]
  td_hide hK [hK]; unfold blk9_ops_a; wp_steps; td_unhide hK [hK]; iApply hK; iFrame

private theorem td_blk9_part2 (w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (smCnt : BitVec 32) (c3 c12 c13 c14 c15 : BitVec 128)
    (b4 b5 b8 b9 b10 b11 : List (BitVec 8))
    (h4 : b4.length = 16) (h5 : b5.length = 16) (h8 : b8.length = 16)
    (h9 : b9.length = 16) (h10 : b10.length = 16) (h11 : b11.length = 16) {K : List VDec.IR.Val → SepProp} :
    (ptsToUninit (ab 0 + 164#64) 16 ∗ ptsToUninit (ab 0 + 180#64) 16 ∗
      ptsToUninit (ab 0 + 196#64) 16 ∗ ptsToUninit (ab 0 + 212#64) 16 ∗
      ptsToUninit (ab 0 + 276#64) 16 ∗
      ptsTo (ab 0 + 444#64) .full b4 ∗ ptsTo (ab 0 + 460#64) .full b5 ∗
      ptsTo (ab 0 + 508#64) .full b8 ∗ ptsTo (ab 0 + 524#64) .full b9 ∗
      ptsTo (ab 0 + 540#64) .full b10 ∗ ptsTo (ab 0 + 556#64) .full b11 ∗
      ptsToUninit (ab 0 + 644#64) 8 ∗ ptsTo (smPtr + 0x68#64) dqSm (leBytes32 smCnt) ∗
      ((ptsTo (ab 0 + 164#64) .full (leBytes128 (word128OfBytesLE b8 0)) ∗
        ptsTo (ab 0 + 180#64) .full (leBytes128 (word128OfBytesLE b9 0)) ∗
        ptsTo (ab 0 + 196#64) .full (leBytes128 (word128OfBytesLE b10 0)) ∗
        ptsTo (ab 0 + 212#64) .full (leBytes128 (word128OfBytesLE b11 0)) ∗
        ptsTo (ab 0 + 276#64) .full (leBytes128 c15) ∗
        ptsTo (ab 0 + 444#64) .full b4 ∗ ptsTo (ab 0 + 460#64) .full b5 ∗
        ptsTo (ab 0 + 508#64) .full b8 ∗ ptsTo (ab 0 + 524#64) .full b9 ∗
        ptsTo (ab 0 + 540#64) .full b10 ∗ ptsTo (ab 0 + 556#64) .full b11 ∗
        ptsTo (ab 0 + 644#64) .full (leBytes64 senderPtr) ∗
        ptsTo (smPtr + 0x68#64) dqSm (leBytes32 smCnt)) -∗
       K (blk9_env2 (ab 0) w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr
         c3 (word128OfBytesLE b4 0) (word128OfBytesLE b5 0)
         (word128OfBytesLE b8 0) (word128OfBytesLE b9 0) (word128OfBytesLE b10 0) (word128OfBytesLE b11 0)
         c12 c13 c14 c15 smCnt))) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit (tdCfg pl m pops) ab blk9_ops_b
      (blk9_env1 (ab 0) w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr c3 c12 c13 c14 c15) K := by
  iStart as [hd164 hd180 hd196 hd212 hd276 hc4p hc5p hc8p hc9p hc10p hc11p hu644 hsmCnt hK]
  td_hide hK [hK]; unfold blk9_ops_b; wp_steps; td_unhide hK [hK]
  dsimp only [blk9_env2, List.cons_append, List.nil_append]; iApply hK; iFrame

end Blk9Ops

section Blocks
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
variable {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
variable {pops : CliProtocolModelOps} {abortPre : SepProp}
variable (E : TdEnv (ctx := ctx) m F K pops abortPre)
variable (ab : AllocaId → BitVec 64) (retPost tailPost : List VDec.IR.Val → SepProp)

theorem td_blk21_ok :
    (ctx ∗ retPost []) ⊢ tdWp pl m pops ab retPost tailPost 21 [] := by
  iStart as [#hctx hret]; wp_ret

include E

theorem td_blk18_ok (pqrBs : List (BitVec 8)) (pa sa : Nat) :
    (ctx ∗ ptsToUninit (ab 0) 204 ∗ RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 1152 ∗ m.Heap pa sa ∗
      ((m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    tdWp pl m pops ab retPost tailPost 18 [] := by
  iStart as [#hctx hu0 hpqr hu1 hheap hret]
  dsimp only [RustVecU8Own]
  iDestruct hpqr as ⟨%pqrCap, %pqrBuf, [%hp hcap hbuf hlen hback]⟩
  rcases hp with ⟨_, hle, hc63, hbnz, _⟩
  dsimp only [ptsToU64]; wp_steps; wp_branch hz
  · have hc0 : pqrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hz)
    subst hc0; simp only [↓reduceIte]; iClear hback
    td_rec 8, hcap, hr0; td_rec 8, hbuf, hr1; td_rec 8, hlen, hr2
    td_merge0 204, [8, 8, 8, 1152], [hu0 hr0 hr1 hr2 hu1], hall
    wp_ret; iApply hret; iFrame
  · have hcnz : pqrCap ≠ 0 := by intro h0; subst h0; simp at hz
    simp only [hcnz, ↓reduceIte]; iDestruct hback as [hbp hbu hblk]
    wp_steps; iMod (reclaim_vec_backing hle) with [hbp hbu] as hbuAll
    td_dealloc pqrBuf, pqrCap, pa, sa, hbnz, [hbuAll hblk hheap]
    wp_steps
    td_rec 8, hcap, hr0; td_rec 8, hbuf, hr1; td_rec 8, hlen, hr2
    td_merge0 204, [8, 8, 8, 1152], [hu0 hr0 hr1 hr2 hu1], hall
    td_jump cliHandshakeTryDecrypt_ir_19
    iApply (td_blk21_ok (ctx := ctx) ab retPost tailPost)
    iSplitL []; · iExact #hctx
    iApply hret; iFrame

theorem td_blk16_ok (rcCap : Nat) (rcBuf : BitVec 64) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (hrc63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63) (hbnz : rcBuf ≠ 0#64) :
    (ctx ∗ ptsToUninit (ab 0) 28 ∗ ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToUninit (ab 0 + 36#64) 168 ∗
      (if rcCap = 0 then emp else ptsToUninit rcBuf (104 * rcCap) ∗ m.Block rcBuf (104 * rcCap)) ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 1152 ∗ m.Heap pa sa ∗
      ((m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    tdWp pl m pops ab retPost tailPost 16 [.i64 rcBuf] := by
  iStart as [#hctx hu0 hcap hu1 hback hpqr hu2 hheap hret]
  dsimp only [ptsToU64]; wp_steps; wp_branch hz
  · have hc0 : rcCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hz)
    subst hc0; simp only [↓reduceIte]; iClear hback
    td_rec 8, hcap, hr0
    td_merge0 28, [8, 168], [hu0 hr0 hu1], hu204
    iApply (td_blk18_ok E ab retPost tailPost pqrBs pa sa); iFrame!
  · have hcnz : rcCap ≠ 0 := by intro h0; subst h0; simp at hz
    simp only [hcnz, ↓reduceIte]; iDestruct hback as [hbu hblk]
    wp_steps
    have hmul : BitVec.ofNat 64 rcCap * BitVec.zeroExtend 64 104#32 = BitVec.ofNat 64 (104 * rcCap) :=
      mul_104_bv (by omega)
    rw [hmul]
    td_dealloc rcBuf, (104 * rcCap), pa, sa, hbnz, [hbu hblk hheap]
    wp_steps; td_jump cliHandshakeTryDecrypt_ir_17
    td_rec 8, hcap, hr0
    td_merge0 28, [8, 168], [hu0 hr0 hu1], hu204
    iApply (td_blk18_ok E ab retPost tailPost pqrBs pa sa); iFrame!

theorem td_blk15_loop_ok (rcCap : Nat) (rcBuf : BitVec 64) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (hrc63 : rcCap < 2 ^ 63) (h104 : 104 * rcCap < 2 ^ 63) (hbnz : rcBuf ≠ 0#64)
    (chs : List ProtoChainData) (doneN : Nat) (hsum : doneN + chs.length ≤ rcCap)
    (hcnz : chs ≠ []) (hcap_nz : rcCap ≠ 0) :
    (ctx ∗ ptsToUninit (ab 0) 28 ∗ ptsToU64 (ab 0 + 28#64) .full (BitVec.ofNat 64 rcCap) ∗
      ptsToUninit (ab 0 + 36#64) 168 ∗ ptsToUninit rcBuf (104 * doneN) ∗
      ProtoChainSliceOwn m.Block (rcBuf + BitVec.ofNat 64 (104 * doneN)) .full chs ∗
      ptsToUninit (rcBuf + BitVec.ofNat 64 (104 * (doneN + chs.length))) (104 * (rcCap - (doneN + chs.length))) ∗
      m.Block rcBuf (104 * rcCap) ∗ RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 1152 ∗ m.Heap pa sa ∗
      ((m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    tdWp pl m pops ab retPost tailPost 15
      [.i64 (rcBuf + BitVec.ofNat 64 (104 * doneN)), .i64 (BitVec.ofNat 64 chs.length), .i64 rcBuf] := by
  induction chs generalizing doneN with
  | nil => exact absurd rfl hcnz
  | cons ch rest ih =>
    simp only [List.length_cons, ProtoChainSliceOwn] at hsum ⊢
    iStart as [#hctx hu0 hcap hu1 hdone [hch hrest] hrem hblk hpqr hu2 hheap hret]
    wp_steps
    td_call 27, 1, 0, dropGlueChainSpec, (E.dropChainOk (rcBuf + BitVec.ofNat 64 (104 * doneN)) ch pa sa)
    iSplitL [hch hheap]
    · iSplit; · rfl
      iFrame
    · iIntros [hchu hheap]
      wp_steps
      iDestruct (u_merge (m := 104 * doneN) (n := 104) (k := 104 * (doneN + 1)) (by omega) rfl) with [hdone hchu] as hdone'
      have hsub : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      wp_branch hne
      · cases rest with
        | nil => simp at hne
        | cons ch2 rest2 =>
          rw [hsub, show 104 * doneN + 104 = 104 * (doneN + 1) by omega]
          rw [← show doneN + 1 + (ch2 :: rest2).length = doneN + ((ch2 :: rest2).length + 1) by simp; omega]
          iApply (ih (doneN + 1) (by simp at hsum ⊢; omega) (by simp)); iFrame!
      · have hnil : rest = [] := by
          have h1 := congrArg BitVec.toNat (show BitVec.ofNat 64 (rest.length + 1) = 1#64 by
            simpa [bne_eq_false_iff_eq] using hne)
          simp only [BitVec.toNat_ofNat] at h1; exact List.eq_nil_of_length_eq_zero (by omega)
        subst hnil; dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.zero_add]; iClear hrest
        iDestruct (u_merge (m := 104 * (doneN + 1)) (n := 104 * (rcCap - (doneN + 1)))
          (k := 104 * rcCap) (by omega) rfl) with [hdone' hrem] as hfull
        iApply (td_blk16_ok E ab retPost tailPost rcCap rcBuf pqrBs pa sa hrc63 h104 hbnz)
        simp only [hcap_nz, ↓reduceIte]; iFrame!

theorem td_blk13_ok (sretPtr w0 : BitVec 64) (tail40 : List (BitVec 8))
    (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (ht40 : tail40.length = 40) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗ MacFailSpeOwn m.Block sretPtr) ∗
      ptsToUninit (ab 0) 28 ∗ VecProtoChainOwn m.Block (ab 0 + 28#64) .full chs ∗
      ptsToUninit (ab 0 + 52#64) 152 ∗ RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 104 ∗ ptsTo (ab 0 + 332#64) .full tail40 ∗
      ptsToUninit (ab 0 + 372#64) 1008 ∗ m.Heap pa sa ∗
      ((MacFailSpeOwn m.Block sretPtr ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    tdWp pl m pops ab retPost tailPost 13 [.i64 sretPtr, .i64 w0] := by
  let b0 := tail40.take 16; let b1 := (tail40.drop 16).take 8; let b2 := tail40.drop 24
  have hb0 : b0.length = 16 := by simp [b0, ht40]
  have hb1 : b1.length = 8 := by simp [b1, ht40]
  have hb2 : b2.length = 16 := by simp [b2, ht40]
  have hsplit : tail40 = b0 ++ b1 ++ b2 := by
    dsimp only [b0, b1, b2]
    rw [List.append_assoc, show tail40.drop 24 = (tail40.drop 16).drop 8 by rw [List.drop_drop],
        List.take_append_drop, List.take_append_drop]
  have ht_sp : ptsTo (ab 0 + 332#64) .full tail40 =
      (ptsTo (ab 0 + 332#64) .full b0 ∗ ptsTo (ab 0 + 348#64) .full (leBytes64 (word64OfBytesLE b1 0)) ∗
        ptsTo (ab 0 + 356#64) .full b2) := by
    rw [leBytes64_word64_exact hb1]; conv_lhs => rw [hsplit]
    rw [← ptsTo_join_step (q := ab 0 + 356#64) (by simp [hb0, hb1]) (by simp [hb0, hb1, hb2]),
        ← ptsTo_join_step (q := ab 0 + 348#64) (by rw [hb0]; bv_omega) (by simp [hb0, hb1])]; sep_perm
  have hsret_t40 : ((ptsTo (sretPtr + 8#64) .full b0 ∗
      ptsTo (sretPtr + 24#64) .full (leBytes64 (word64OfBytesLE b1 0))) ∗
      ptsTo (sretPtr + 32#64) .full b2) = ptsTo (sretPtr + 8#64) .full tail40 := by
    rw [leBytes64_word64_exact hb1, hsplit,
        ptsTo_join_step (by rw [hb0]; bv_omega) (by simp [hb0, hb1]),
        ptsTo_join_step (by simp [hb0, hb1]) (by simp [hb0, hb1, hb2])]
  iStart as [#hctx hsret hwand hu0 hrcs hu52 hpqr hu228 ht40p hu372 hheap hret]
  dsimp only [VecProtoChainOwn]
  iDestruct hrcs as ⟨%rcCap, %rcBuf, [%hp hcap hbuf hlen hback]⟩
  rcases hp with ⟨_, hrc_le, hrc63, h104, hbnz, _, _⟩
  rw [ht_sp]; iDestruct ht40p as [hb0p hb1p hb2p]
  dsimp only [ptsToU64]
  iDestruct (u_split_l0 sretPtr, [8, 16, 8, 16]) with [hsret] as [hs0 hs1 hs2 hs3]
  iDestruct (u_split_l (ab 0), 228, [64, 16, 8, 16]) with [hu228] as [hu228a hu292 hu308 hu316]
  rw [ab_add (ab 0) (a := 28) (b := 8) (c := 36), ab_add (ab 0) (a := 28) (b := 16) (c := 44)]
  wp_steps
  td_ld64 36, 44, (by simp : (leBytes64 rcBuf).length = 8),
    (by simp : (leBytes64 (BitVec.ofNat 64 chs.length)).length = 8), [hbuf hlen]
  rw [leBytes128_word128_exact hb0, leBytes128_word128_exact hb2]
  iCombine hs1 hs2 hs3 as hsTail; rw [hsret_t40]
  iCombine hs0 hsTail as hsErrIn; iApplyWand hwand hsErrIn as herr
  td_rec 8, hbuf, hrbuf; td_rec 8, hlen, hrlen
  td_merge 36, [8, 8, 152], [hrbuf hrlen hu52], hu36
  td_recl 16, hb0, hu292, hr292; td_rec 8, hu308, hr308
  td_recl 16, hb0, hb0p, hrb0; td_rec 8, hb1p, hrb1; td_recl 16, hb2, hb2p, hrb2
  td_merge 228, [64, 16, 8, 16, 16, 8, 16, 1008], [hu228a hr292 hr308 hu316 hrb0 hrb1 hrb2 hu372], hu228All
  wp_branch hlen0
  · have hnil : chs = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hlen0))
    subst hnil; dsimp only [ProtoChainSliceOwn, List.length_nil, Nat.mul_zero, Nat.sub_zero]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    iApply (td_blk16_ok E ab retPost tailPost rcCap rcBuf pqrBs pa sa hrc63 h104 hbnz)
    dsimp only [ptsToU64]
    by_cases h0 : rcCap = 0
    · simp only [h0, ↓reduceIte]; iFrame; iIntros [hh hall]; iApply hret; iFrame
    · simp only [h0, ↓reduceIte, emp_sepConj]; iDestruct hback as [hb1 hb2]
      iFrame; iIntros [hh hall]; iApply hret; iFrame
  · have hcnz : chs ≠ [] := by intro h0; subst h0; simp at hlen0
    have hcap_nz : rcCap ≠ 0 := by cases chs with | nil => exact absurd rfl hcnz | cons _ _ => simp at hrc_le; omega
    simp only [hcap_nz, ↓reduceIte]; iDestruct hback as [hsl hrem hblk]
    wp_steps; td_jump cliHandshakeTryDecrypt_ir_14
    have hloop := td_blk15_loop_ok E ab retPost tailPost rcCap rcBuf pqrBs pa sa hrc63 h104 hbnz
      chs 0 (by omega) hcnz hcap_nz
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
        AtomSep.ptsToUninit_zero, Nat.zero_add] at hloop
    iApply (hloop); dsimp only [ptsToU64]; iFrame
    iIntros [hh hall]; iApply hret; iFrame

theorem td_blk63_ok (sretPtr w0 bufPtr : BitVec 64) (bufCap : Nat) (tail40 : List (BitVec 8))
    (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (ht40 : tail40.length = 40) (hbuf_nz : bufPtr ≠ 0#64) :
    (ctx ∗ ptsToUninit bufPtr bufCap ∗ m.Block bufPtr bufCap ∗ ptsToUninit sretPtr 48 ∗
      ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗ MacFailSpeOwn m.Block sretPtr) ∗
      ptsToUninit (ab 0) 28 ∗ VecProtoChainOwn m.Block (ab 0 + 28#64) .full chs ∗
      ptsToUninit (ab 0 + 52#64) 152 ∗ RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗
      ptsToUninit (ab 0 + 228#64) 104 ∗ ptsTo (ab 0 + 332#64) .full tail40 ∗
      ptsToUninit (ab 0 + 372#64) 1008 ∗ m.Heap pa sa ∗
      ((MacFailSpeOwn m.Block sretPtr ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    tdWp pl m pops ab retPost tailPost 63
      [.i64 bufPtr, .i64 (BitVec.ofNat 64 bufCap), .i64 sretPtr, .i64 w0] := by
  iStart as [#hctx hbu hblk hsret hwand hu0 hrcs hu52 hpqr hu228 ht40p hu372 hheap hret]
  wp_steps
  td_dealloc bufPtr, bufCap, pa, sa, hbuf_nz, [hbu hblk hheap]
  wp_steps; td_jump cliHandshakeTryDecrypt_ir_63
  iApply (td_blk13_ok E ab retPost tailPost sretPtr w0 tail40 chs pqrBs pa sa ht40); iFrame!

theorem td_blk58_ok (sretPtr w0 bufPtr : BitVec 64) (bufCap : Nat) (tail40 : List (BitVec 8))
    (chs : List ProtoChainData) (pqrBs : List (BitVec 8)) (pa sa : Nat)
    (ht40 : tail40.length = 40) (hbuf_nz : bufPtr ≠ 0#64) :
    (ctx ∗ ptsToUninit bufPtr bufCap ∗ m.Block bufPtr bufCap ∗ ptsToUninit sretPtr 48 ∗
      ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗ MacFailSpeOwn m.Block sretPtr) ∗
      ptsToUninit (ab 0) 12 ∗ ptsToU64 (ab 0 + 12#64) .full bufPtr ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
      VecProtoChainOwn m.Block (ab 0 + 28#64) .full chs ∗ ptsToUninit (ab 0 + 52#64) 152 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full pqrBs ∗ ptsToUninit (ab 0 + 228#64) 104 ∗
      ptsTo (ab 0 + 332#64) .full tail40 ∗ ptsToUninit (ab 0 + 372#64) 1008 ∗ m.Heap pa sa ∗
      ((MacFailSpeOwn m.Block sretPtr ∗ m.Heap pa sa ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    tdWp pl m pops ab retPost tailPost 58
      [.i64 (BitVec.ofNat 64 bufCap), .i64 sretPtr, .i64 w0] := by
  iStart as [#hctx hbu hblk hsret hwand hu0 hptr hu20 hrcs hu52 hpqr hu228 ht40p hu372 hheap hret]
  dsimp only [ptsToU64]; wp_steps; td_jump cliHandshakeTryDecrypt_ir_58
  td_rec 8, hptr, hr12
  td_merge0 12, [8, 8], [hu0 hr12 hu20], hu28
  iApply (td_blk63_ok E ab retPost tailPost sretPtr w0 bufPtr bufCap tail40 chs pqrBs pa sa ht40 hbuf_nz); iFrame!

theorem td_spqr_err_finish (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
      cliHandshakeTryDecryptHints.layout.allocaOffs ab)
    (sretPtr spqrPtr w0 : BitVec 64) (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState)
    (spqrState t40 : List (BitVec 8)) (spqrCap paE saE : Nat)
    (ht40 : t40.length = 40) (hspqr_le : spqrState.length ≤ spqrCap) (hspqr_nz : spqrPtr ≠ 0#64) :
    (ctx ∗ ptsToUninit sretPtr 48 ∗
      ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full t40) -∗ MacFailSpeOwn m.Block sretPtr) ∗
      ptsToUninit (ab 0) 12 ∗ ptsToU64 (ab 0 + 12#64) .full spqrPtr ∗ ptsToUninit (ab 0 + 20#64) 8 ∗
      RatchetStateOwn m.Block (ab 0 + 28#64) .full rs2 ∗
      RustVecU8Own m.Block (ab 0 + 204#64) .full tr.pqrState ∗
      IdentityKeyAt (ab 0 + 228#64) .full tr.localIdentityKey ∗
      IdentityKeyAt (ab 0 + 260#64) .full tr.remoteIdentityKey ∗
      ptsToUninit (ab 0 + 292#64) 40 ∗ ptsTo (ab 0 + 332#64) .full t40 ∗
      ptsToUninit (ab 0 + 372#64) 1008 ∗
      (if spqrCap = 0 then emp else ptsTo spqrPtr .full spqrState ∗
        ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrState.length) (spqrCap - spqrState.length) ∗
        m.Block spqrPtr spqrCap) ∗
      m.Heap paE saE ∗
      ((MacFailSpeOwn m.Block sretPtr ∗ m.Heap paE saE ∗ ptsToUninit (ab 0) 1380) -∗ retPost [])) ⊢
    if spqrCap = 0 then
      tdWp pl m pops ab retPost tailPost 13 [.i64 sretPtr, .i64 w0]
    else
      tdWp pl m pops ab retPost tailPost 58 [.i64 (BitVec.ofNat 64 spqrCap), .i64 sretPtr, .i64 w0] := by
  by_cases hsz : spqrCap = 0
  · simp only [hsz, ↓reduceIte]
    iStart as [#hctx hsret hwand hu0 hspP hu20 hrs2 hpqr hlik hrik hu292 ht40p hu372 hspBack hheap hret]
    iCombine hrs2 hpqr hlik hrik as htrP
    iMod (reclaim_tr_from_parts m.Block ab hab tr rs2) with [htrP] as [hrcs hu52 hpqr hu228_64]
    iDestruct (u_merge_ab (k := 104)) with [hu228_64 hu292] as hu228_104
    iMod (ptsToU64_to_uninit (ab 0 + 12#64) spqrPtr) with [hspP] as hr12
    td_merge0 12, [8, 8], [hu0 hr12 hu20], hu0_28
    iApply (td_blk13_ok E ab retPost tailPost sretPtr w0 t40 (rs2.receiverChains.map .ofReceiverChain)
      tr.pqrState paE saE ht40); iFrame
  · simp only [hsz, ↓reduceIte]
    iStart as [#hctx hsret hwand hu0 hspP hu20 hrs2 hpqr hlik hrik hu292 ht40p hu372 hspBack hheap hret]
    iCombine hrs2 hpqr hlik hrik as htrP
    iMod (reclaim_tr_from_parts m.Block ab hab tr rs2) with [htrP] as [hrcs hu52 hpqr hu228_64]
    iDestruct (u_merge_ab (k := 104)) with [hu228_64 hu292] as hu228_104
    iDestruct hspBack as [hspBs hspUn hspBlk]
    iCombine hspBs hspUn as hspAll; iMod (reclaim_vec_backing hspqr_le) with [hspAll] as hspUnAll
    iApply (td_blk58_ok E ab retPost tailPost sretPtr w0 spqrPtr spqrCap t40
      (rs2.receiverChains.map .ofReceiverChain) tr.pqrState paE saE ht40 hspqr_nz); iFrame

/-! ## 5. Stage 1 & 2a (Straight-Line Path to `blk 45`) -/

variable (hab : AllocaBaseBoundsMod16Ok cliHandshakeTryDecryptIR.allocas
  cliHandshakeTryDecryptHints.layout.allocaOffs ab)
include hab

omit [SepPersistent ctx] E hab in
private theorem td_blk6_split_rik (b : BitVec 64) (rb : List (BitVec 8)) (hrb32 : rb.length = 32) :
    ptsTo (b + 372#64 + 2#64) .full rb ⊢
      (ptsTo (b + 374#64) .full (rb.take 4) ∗ ptsTo (b + 378#64) .full ((rb.drop 4).take 2) ∗
        ptsTo (b + 380#64) .full ((rb.drop 6).take 8) ∗ ptsTo (b + 388#64) .full ((rb.drop 14).take 8) ∗
        ptsTo (b + 396#64) .full [rb.getD 22 0#8] ∗ ptsTo (b + 397#64) .full ((rb.drop 23).take 8) ∗
        ptsTo (b + 405#64) .full [rb.getD 31 0#8]) := Entails.of_eq (by
  rw [ab_add b (a := 372) (b := 2) (c := 374),
      ptsTo_split2 (bs := rb) (n := 4) (by omega) (by omega),
      ptsTo_split2 (bs := rb.drop 4) (n := 2) (by simp [hrb32]) (by simp [hrb32]),
      ptsTo_split2 (bs := (rb.drop 4).drop 2) (n := 8) (by simp [hrb32]) (by simp [hrb32]),
      ptsTo_split2 (bs := ((rb.drop 4).drop 2).drop 8) (n := 8) (by simp [hrb32]) (by simp [hrb32]),
      ptsTo_split2 (bs := (((rb.drop 4).drop 2).drop 8).drop 8) (n := 1) (by simp [hrb32]) (by simp [hrb32]),
      ptsTo_split2 (bs := ((((rb.drop 4).drop 2).drop 8).drop 8).drop 1) (n := 8) (by simp [hrb32]) (by simp [hrb32])]
  have hb22 : (rb.drop 22).take 1 = [rb.getD 22 0#8] := list_take1_drop rb 22 0#8 (by omega)
  have hb31 : rb.drop 31 = [rb.getD 31 0#8] := by
    rw [← List.take_of_length_le (show (rb.drop 31).length ≤ 1 by simp [hrb32])]
    exact list_take1_drop rb 31 0#8 (by omega)
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, hb22, hb31])

omit [SepPersistent ctx] E hab in
private theorem td_blk6_resplit_372 (b : BitVec 64) (r2 r3 : List (BitVec 8))
    (hr2 : r2.length = 8) (hr3 : r3.length = 8) :
    (ptsTo (b + 372#64) .full (leBytes64 (word64OfBytesLE r2 0)) ∗
      ptsTo (b + 380#64) .full [(word64OfBytesLE r3 0).truncate 8]) =
    (ptsTo (b + 372#64) .full [r2.getD 0 0#8] ∗
      ptsTo (b + 373#64) .full (leBytes64 (word64OfBytesLE (r2.drop 1 ++ [r3.getD 0 0#8]) 0))) := by
  rw [leBytes64_word64_exact hr2, word64_trunc8 hr3, leBytes64_word64_exact (by simp [hr2])]
  have hr2_eq : r2 = [r2.getD 0 0#8] ++ r2.drop 1 := by
    conv_lhs => rw [← List.take_append_drop 1 r2]
    congr 1; simpa using list_take1_drop r2 0 0#8 (by omega)
  rw [ptsTo_join_step (by rw [hr2]; bv_omega) (by simp [hr2]),
      show r2 ++ [r3.getD 0 0#8] = [r2.getD 0 0#8] ++ (r2.drop 1 ++ [r3.getD 0 0#8]) by
        rw [← List.append_assoc, ← hr2_eq], ptsTo_append (by simp [hr2])]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

omit [SepPersistent ctx] E hab in
private theorem td_blk6_pack_rik (b : BitVec 64) (remoteIk : IdentityKey)
    (hb : (b + 28#64).toNat + 32 ≤ 2 ^ 64) :
    let rb := remoteIk.publicKey.bytes.toList
    let r0 := rb.take 4; let r1 := (rb.drop 4).take 2; let r2 := (rb.drop 6).take 8
    let r3 := (rb.drop 14).take 8; let r4 := rb.getD 22 0#8; let r5 := (rb.drop 23).take 8
    let r6 := rb.getD 31 0#8
    ((((((ptsTo (b + 28#64) .full (leBytes32 (word32OfBytesLE r0 0)) ∗
      ptsTo (b + 32#64) .full (leBytes16 ((BitVec.zeroExtend 32 ((BitVec.zeroExtend 32 (word16OfBytesLE r1 0)).truncate 16)).truncate 16))) ∗
      ptsTo (b + 34#64) .full [(word64OfBytesLE r2 0).truncate 8]) ∗
      ptsTo (b + 35#64) .full (leBytes64 (word64OfBytesLE (r2.drop 1 ++ [r3[0]?.getD 0#8]) 0))) ∗
      ptsTo (b + 43#64) .full (leBytes64 (BitVec.truncate 64 ((BitVec.zeroExtend 64 (BitVec.zeroExtend 32 r4) ++ word64OfBytesLE r3 0) >>> 8)))) ∗
      ptsTo (b + 51#64) .full (leBytes64 (word64OfBytesLE r5 0))) ∗
      ptsTo (b + 59#64) .full [r6]) ⊢ IdentityKeyAt (b + 28#64) .full remoteIk := by
  intro rb r0 r1 r2 r3 r4 r5 r6
  have hrb32 : rb.length = 32 := remoteIk.publicKey.bytes.toList_length
  have hr0 : r0.length = 4 := by simp [r0, hrb32]
  have hr1 : r1.length = 2 := by simp [r1, hrb32]
  have hr2 : r2.length = 8 := by simp [r2, hrb32]
  have hr3 : r3.length = 8 := by simp [r3, hrb32]
  have hr5 : r5.length = 8 := by simp [r5, hrb32]
  dsimp only [IdentityKeyAt, PublicKeyAt]
  rw [trunc16_zext32, trunc16_zext32, word64_trunc8 hr2, extr64_8_bytes hr3, leBytes32_word32_exact hr0,
      leBytes16_word16_exact hr1, leBytes64_word64_exact (by simp [hr2]),
      leBytes64_word64_exact (by simp [hr3]), leBytes64_word64_exact hr5]
  refine pure_sepConj_intro_left hb ?_
  have hcat : r0 ++ r1 ++ [r2.getD 0 0#8] ++ (r2.drop 1 ++ [r3[0]?.getD 0#8]) ++ (r3.drop 1 ++ [r4]) ++ r5 ++ [r6] = rb := by
    have hr2c : [r2.getD 0 0#8] ++ r2.drop 1 = r2 := by
      conv_rhs => rw [← List.take_append_drop 1 r2]
      congr 1; simpa using (list_take1_drop r2 0 0#8 (by omega)).symm
    have hr3c : [r3.getD 0 0#8] ++ r3.drop 1 = r3 := by
      conv_rhs => rw [← List.take_append_drop 1 r3]
      congr 1; simpa using (list_take1_drop r3 0 0#8 (by omega)).symm
    have hb22 : [r4] = (rb.drop 22).take 1 := (list_take1_drop rb 22 0#8 (by omega)).symm
    have hb31 : [r6] = rb.drop 31 := by
      rw [← List.take_of_length_le (show (rb.drop 31).length ≤ 1 by simp [hrb32])]
      exact (list_take1_drop rb 31 0#8 (by omega)).symm
    change r0 ++ r1 ++ [r2.getD 0 0#8] ++ (r2.drop 1 ++ [r3.getD 0 0#8]) ++ (r3.drop 1 ++ [r4]) ++ r5 ++ [r6] = rb
    simp only [List.append_assoc]
    rw [← List.append_assoc [r2.getD 0 0#8], hr2c, ← List.append_assoc [r3.getD 0 0#8], hr3c, hb22, hb31]
    dsimp only [r0, r1, r2, r3, r5]
    rw [show rb.drop 31 = (rb.drop 23).drop 8 by simp [List.drop_drop], List.take_append_drop,
        show rb.drop 23 = (rb.drop 22).drop 1 by simp [List.drop_drop], List.take_append_drop,
        show rb.drop 22 = (rb.drop 14).drop 8 by simp [List.drop_drop], List.take_append_drop,
        show rb.drop 14 = (rb.drop 6).drop 8 by simp [List.drop_drop], List.take_append_drop,
        show rb.drop 6 = (rb.drop 4).drop 2 by simp [List.drop_drop], List.take_append_drop,
        List.take_append_drop]
  rw [ptsTo_join_step (by rw [hr0]; bv_omega) (by simp [hr0, hr1]),
      ptsTo_join_step (by simp [hr0, hr1]) (by simp [hr0, hr1]),
      ptsTo_join_step (by simp [hr0, hr1]) (by simp [hr0, hr1, hr2]),
      ptsTo_join_step (by simp [hr0, hr1, hr2]) (by simp [hr0, hr1, hr2, hr3]),
      ptsTo_join_step (by simp [hr0, hr1, hr2, hr3]) (by simp [hr0, hr1, hr2, hr3, hr5]),
      ptsTo_join_step (by simp [hr0, hr1, hr2, hr3, hr5]) (by simp [hr0, hr1, hr2, hr3, hr5]), hcat]
  exact Entails.rfl

theorem td_blk6_some_ok (statePtr sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64)
    (dqS dqR : Dfrac) (localIk remoteIk : IdentityKey)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32) :
    (ctx ∗ ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 28#64) 344 ∗
      RemoteIkResultOwn m.Block (ab 0 + 372#64) .full (.ok (some remoteIk)) ∗
      ptsToUninit (ab 0 + 428#64) 824 ∗ IdentityKeyAt (ab 0 + 1252#64) .full localIk ∗
      ptsToUninit (ab 0 + 1284#64) 96 ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      (∀ₛ selfW : BitVec 64,
        ⌜(selfW.truncate 32 != 0#32) = isSameAccountBool localIk recipientName remoteIk senderName⌝ -∗
        (ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          ptsToUninit (ab 0 + 28#64) 1352 ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32) -∗
        tdWp pl m pops ab retPost tailPost 8
          [.i64 statePtr, .i64 selfW, .i64 sretPtr, .i64 smPtr,
           .i64 sessType32, .i64 receiverPtr, .i64 msgType32])) ⊢
    tdWp pl m pops ab retPost tailPost 6
      [.i64 receiverPtr, .i64 statePtr, .i64 sretPtr, .i64 smPtr, .i64 sessType32, .i64 msgType32] := by
  iStart as [#hctx hu0 hsender hu28 hrem hu428 hlik hu1284 hsAddr hrAddr hk8]
  td_hide hk8 [hk8]
  dsimp only [RemoteIkResultOwn]; iDestruct hrem as ⟨%pad22, [%hp22 ht0 ht1 hrik hpad22]⟩
  dsimp only [IdentityKeyAt, PublicKeyAt, ptsToU8]; iDestruct hrik as [%_hrikB hrikP]
  let rb := remoteIk.publicKey.bytes.toList
  have hrb32 : rb.length = 32 := remoteIk.publicKey.bytes.toList_length
  let r0 := rb.take 4; let r1 := (rb.drop 4).take 2; let r2 := (rb.drop 6).take 8
  let r3 := (rb.drop 14).take 8; let r4 := rb.getD 22 0#8; let r5 := (rb.drop 23).take 8
  let r6 := rb.getD 31 0#8
  have hr0 : r0.length = 4 := by simp [r0, hrb32]
  have hr1 : r1.length = 2 := by simp [r1, hrb32]
  have hr2 : r2.length = 8 := by simp [r2, hrb32]
  have hr3 : r3.length = 8 := by simp [r3, hrb32]
  have hr5 : r5.length = 8 := by simp [r5, hrb32]
  td_ab ht1, 372, 1, 373
  iDestruct (td_blk6_split_rik (ab 0) rb hrb32) with [hrikP] as [hr0p hr1p hr2p hr3p hr4p hr5p hr6p]
  td_ab hpad22, 372, 34, 406
  iDestruct (u_split_l (ab 0), 28, [296, 8, 1, 39]) with [hu28] as [hu28a hu324 hu332 hu333]
  iDestruct (u_split_l (ab 0), 428, [520, 4, 2, 298]) with [hu428] as [hu428a hu948 hu952 hu954]
  wp_steps
  td_ld64 380, 388, hr2, hr3, [hr2p hr3p]
  wp_branch hbit
  · exfalso; revert hbit; decide
  · td_rec 1, ht0, hm372; td_rec 1, ht1, hm373
    td_recl 4, hr0, hr0p, hm374; td_recl 2, hr1, hr1p, hm378
    td_recl 8, hr2, hr2p, hm380; td_recl 8, hr3, hr3p, hm388
    td_rec 1, hr4p, hm396; td_recl 8, hr5, hr5p, hm397
    td_rec 1, hr6p, hm405; td_recl 22, hp22.2, hpad22, hm406
    td_merge 372, [1, 1, 4, 2, 8, 8, 1, 8, 1, 22], [hm372 hm373 hm374 hm378 hm380 hm388 hm396 hm397 hm405 hm406], hu372All
    iDestruct (u_split_l (ab 0), 372, [8, 1, 47]) with [hu372All] as [hu372a hu380 hu381]
    iDestruct (u_split_l (ab 0), 28, [4, 2, 1, 8, 8, 8, 1, 264]) with [hu28a] as
      [hu28_4 hu32 hu34 hu35_8 hu43 hu51 hu59_1 hu60]
    dsimp only [ptsToU64]; wp_steps
    iCombine hu372a hu380 as h372_9
    iDestruct (Entails.of_eq (td_blk6_resplit_372 (ab 0) r2 r3 hr2 hr3)) with [h372_9] as [h372_1 h373_8]
    wp_steps
    iCombine hu28_4 hu32 hu34 hu35_8 hu43 hu51 hu59_1 as hrikParts
    iDestruct (td_blk6_pack_rik (ab 0) remoteIk (ab0_off_bound hab (off := 28) (len := 32) (by omega))) with [hrikParts] as hrikAt28
    td_hide hFrm6 [hu0 hsender hu60 hu324 hu332 hu333 h372_1 h373_8 hu381 hu428a hu948 hu952 hu954 hu1284 hk8]
    td_call 4, 4, 1, identityKeyIsSameAccountSpec,
      (E.pext.identity_key_same_account_ok (ab 0 + 1252#64) receiverPtr (ab 0 + 28#64) senderPtr
        .full dqR .full dqS localIk recipientName recipientDev32 remoteIk senderName senderDev32)
    iSplitL [hlik hrAddr hrikAt28 hsAddr]
    · iSplit; · exact ⟨rfl, rfl, rfl, rfl⟩
      dsimp only [IdentityKeyAt, PublicKeyAt]; iFrame
    · iIntros %resW [%hresW hlik hrAddr hrikAt28 hsAddr]
      change resW = _ at hresW
      wp_steps; td_jump cliHandshakeTryDecrypt_ir_7
      td_unhide hFrm6 [hu0 hsender hu60 hu324 hu332 hu333 h372_1 h373_8 hu381 hu428a hu948 hu952 hu954 hu1284 hk8]
      dsimp only [IdentityKeyAt, PublicKeyAt]
      iDestruct hlik as [%_h1 hlikP]; iDestruct hrikAt28 as [%_h2 hrikP]
      td_recl 32, remoteIk.publicKey.bytes.toList_length, hrikP, hr28
      td_rec 8, hu324, hr324; td_rec 1, hu332, hr332
      td_rec 1, h372_1, hr372; td_rec 8, h373_8, hr373
      td_rec 4, hu948, hr948; td_rec 2, hu952, hr952
      td_recl 32, localIk.publicKey.bytes.toList_length, hlikP, hr1252
      td_merge 28, [32, 264, 8, 1, 39, 1, 8, 47, 520, 4, 2, 298, 32, 96],
        [hr28 hu60 hr324 hr332 hu333 hr372 hr373 hu381 hu428a hr948 hr952 hu954 hr1252 hu1284], hu28All
      have hres_bool : ((BitVec.zeroExtend 64 (resW.truncate 32)).truncate 32 != 0#32) =
          isSameAccountBool localIk recipientName remoteIk senderName := by
        rw [zext64_trunc32, hresW]; cases isSameAccountBool localIk recipientName remoteIk senderName <;> decide
      td_unhide hk8 [hk8]; iSpecialize hk8 with (BitVec.zeroExtend 64 (resW.truncate 32))
      iApply hk8; iSplit; · exact hres_bool
      iFrame

theorem td_blk0_to_8_ok (sretPtr statePtr senderPtr receiverPtr smPtr msgTypeV sessType : BitVec 64)
    (dqS dqR : Dfrac) (sd : ProtoSessionData) (localIk remoteIk : IdentityKey)
    (senderName : List (BitVec 8)) (senderDev32 : BitVec 32)
    (recipientName : List (BitVec 8)) (recipientDev32 : BitVec 32)
    (hlik_len : sd.localIdentityPublic.length < 2 ^ 63) (hrik_len : sd.remoteIdentityPublic.length < 2 ^ 63)
    (hloc_ok : decodeIdentityKey sd.localIdentityPublic = .ok localIk)
    (hrem_ne : sd.remoteIdentityPublic.isEmpty = false)
    (hrem_ok : decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk) :
    (ctx ∗ ptsToUninit (ab 0) 1380 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
      ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
      ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32 ∗
      (∀ₛ selfW : BitVec 64,
        ⌜(selfW.truncate 32 != 0#32) = evalIsSelfSend sd recipientName senderName⌝ -∗
        (ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          ptsToUninit (ab 0 + 28#64) 1352 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
          ProtocolAddressOwn m.Block senderPtr dqS senderName senderDev32 ∗
          ProtocolAddressOwn m.Block receiverPtr dqR recipientName recipientDev32) -∗
        tdWp pl m pops ab retPost tailPost 8
          [.i64 statePtr, .i64 selfW, .i64 sretPtr, .i64 smPtr,
           .i64 (BitVec.zeroExtend 64 (sessType.truncate 32)), .i64 receiverPtr,
           .i64 (BitVec.zeroExtend 64 (msgTypeV.truncate 32))])) ⊢
    tdWp pl m pops ab retPost tailPost 0
      [.i64 sretPtr, .i64 statePtr, .i64 senderPtr, .i64 receiverPtr,
       .i64 smPtr, .i64 msgTypeV, .i64 sessType] := by
  iStart as [#hctx huAll hstate hsAddr hrAddr hk8]
  iDestruct (u_split_l0 (ab 0), [20, 8, 344, 56, 952]) with [huAll] as [hu0 hu20 hu28 hu372_56 hu428]
  wp_steps
  td_call_sret 9, 1, 0, sessionStateLocalIkSpec,
    (E.pext.session_state_local_ik_ok (ab 0 + 372#64) statePtr .full sd)
  iSplitL [hu372_56 hstate]
  · iSplit; · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 56) (by omega), hlik_len⟩
    iFrame
  · iIntros [hlikRes hstate]
    rw [hloc_ok]; dsimp only [LocalIkResultOwn, IdentityKeyAt, PublicKeyAt, ptsToU8]
    iDestruct hlikRes as ⟨%pad23, [%hp23 htag [%_hlikB hlikP] hpad23]⟩
    wp_steps; wp_branch heq
    · exfalso; revert heq; decide
    · let lb := localIk.publicKey.bytes.toList
      have hlb32 : lb.length = 32 := localIk.publicKey.bytes.toList_length
      let l0 := lb.take 4; let l1 := (lb.drop 4).take 3; let l2 := (lb.drop 7).take 8
      let l3 := (lb.drop 15).take 8; let l4 := (lb.drop 23).take 8; let l5 := lb.getD 31 0#8
      have hl0 : l0.length = 4 := by simp [l0, hlb32]
      have hl1 : l1.length = 3 := by simp [l1, hlb32]
      have hl2 : l2.length = 8 := by simp [l2, hlb32]
      have hl3 : l3.length = 8 := by simp [l3, hlb32]
      have hl4 : l4.length = 8 := by simp [l4, hlb32]
      have hsp_l : ptsTo (ab 0 + 373#64) .full lb =
          (ptsTo (ab 0 + 373#64) .full l0 ∗ ptsTo (ab 0 + 377#64) .full l1 ∗
            ptsTo (ab 0 + 380#64) .full l2 ∗ ptsTo (ab 0 + 388#64) .full l3 ∗
            ptsTo (ab 0 + 396#64) .full l4 ∗ ptsTo (ab 0 + 404#64) .full [l5]) := by
        rw [ptsTo_split2 (bs := lb) (n := 4) (by omega) (by omega),
            ptsTo_split2 (bs := lb.drop 4) (n := 3) (by simp [hlb32]) (by simp [hlb32]),
            ptsTo_split2 (bs := (lb.drop 4).drop 3) (n := 8) (by simp [hlb32]) (by simp [hlb32]),
            ptsTo_split2 (bs := ((lb.drop 4).drop 3).drop 8) (n := 8) (by simp [hlb32]) (by simp [hlb32]),
            ptsTo_split2 (bs := (((lb.drop 4).drop 3).drop 8).drop 8) (n := 8) (by simp [hlb32]) (by simp [hlb32])]
        have hb31 : lb.drop 31 = [l5] := by
          rw [← List.take_of_length_le (show (lb.drop 31).length ≤ 1 by simp [hlb32])]
          exact list_take1_drop lb 31 0#8 (by omega)
        simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, hb31]; rfl
      rw [show BitVec.ofNat 64 (372 + 1) = 373#64 from rfl,
          show BitVec.ofNat 64 (372 + 33) = 405#64 from rfl,
          show localIk.publicKey.bytes.toList = lb from rfl, hsp_l]
      iDestruct hlikP as [hl0p hl1p hl2p hl3p hl4p hl5p]
      iDestruct (u_split_l (ab 0), 428, [648, 8, 1, 167, 4, 3, 8, 8, 8, 1, 96]) with [hu428] as
        [hu428a hu1076 hu1084 hu1085a hu1252 hu1256 hu1259_8 hu1267 hu1275 hu1283_1 hu1284]
      wp_steps
      have h373_re : (ptsTo (ab 0 + 373#64) .full l0 ∗ ptsTo (ab 0 + 377#64) .full l1) =
          (ptsTo (ab 0 + 373#64) .full (lb.take 3) ∗ ptsTo (ab 0 + 376#64) .full ((lb.drop 3).take 4)) := by
        rw [ptsTo_join_step (by rw [hl0]; bv_omega) (by simp [hl0, hl1]),
            show l0 ++ l1 = lb.take 3 ++ (lb.drop 3).take 4 by
              dsimp only [l0, l1]
              have h7 : lb.take 7 = lb.take 4 ++ (lb.drop 4).take 3 := by
                rw [← List.take_append_drop 4 (lb.take 7), List.take_take, Nat.min_eq_left (by omega), List.drop_take]
              have h7' : lb.take 7 = lb.take 3 ++ (lb.drop 3).take 4 := by
                rw [← List.take_append_drop 3 (lb.take 7), List.take_take, Nat.min_eq_left (by omega), List.drop_take]
              rw [← h7, h7'], ptsTo_append (by simp [hlb32])]
        simp [hlb32]
      iCombine hl0p hl1p as h373_7; rw [h373_re]; iDestruct h373_7 as [h373_3 h376_4]
      wp_steps
      td_ld64 388, 396, hl3, hl4, [hl3p hl4p]
      rw [show BitVec.ofNat 64 (1380 + 18446744073709551488) = 1252#64 from rfl]; wp_steps
      have h1252_sp : ptsTo (ab 0 + 1252#64) .full (leBytes32 (word32OfBytesLE l0 0)) =
          (ptsTo (ab 0 + 1252#64) .full (lb.take 3) ∗ ptsTo (ab 0 + 1255#64) .full (l0.drop 3)) := by
        rw [leBytes32_word32_exact hl0, ptsTo_split2 (bs := l0) (n := 3) (by omega) (by omega),
            show l0.take 3 = lb.take 3 by simp [l0, List.take_take]]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [h1252_sp]; iDestruct hu1252 as [h1252_3 h1255_1]
      td_recl 1, (by simp [hl0] : (l0.drop 3).length = 1), h1255_1, hr1255_1
      iDestruct (u_merge_ab (k := 4)) with [hr1255_1 hu1256] as hu1255_4
      wp_steps; rw [show BitVec.ofNat 64 (1380 + 18446744073709551519) = 1283#64 from rfl]; wp_steps
      td_rec 1, htag, hr372; td_recl 3, (by simp [hlb32] : (lb.take 3).length = 3), h373_3, hr373
      td_recl 4, (by simp [hlb32] : ((lb.drop 3).take 4).length = 4), h376_4, hr376; td_recl 8, hl2, hl2p, hr380
      td_recl 8, hl3, hl3p, hr388; td_recl 8, hl4, hl4p, hr396
      td_rec 1, hl5p, hr404; td_recl 23, hp23.2, hpad23, hr405
      td_merge 372, [1, 3, 4, 8, 8, 8, 1, 23], [hr372 hr373 hr376 hr380 hr388 hr396 hr404 hr405], hu372_56
      td_rec 8, hu1076, hr1076; td_rec 1, hu1084, hr1084
      td_merge 428, [648, 8, 1, 167], [hu428a hr1076 hr1084 hu1085a], hu428_824
      have hpack_lik :
          (((((ptsTo (ab 0 + 1252#64) .full (lb.take 3) ∗
            ptsTo (ab 0 + 1255#64) .full (leBytes32 (word32OfBytesLE ((lb.drop 3).take 4) 0))) ∗
            ptsTo (ab 0 + 1259#64) .full (leBytes64 (word64OfBytesLE l2 0))) ∗
            ptsTo (ab 0 + 1267#64) .full (leBytes64 (word64OfBytesLE l3 0))) ∗
            ptsTo (ab 0 + 1275#64) .full (leBytes64 (word64OfBytesLE l4 0))) ∗
            ptsTo (ab 0 + 1283#64) .full [l5]) ⊢ IdentityKeyAt (ab 0 + 1252#64) .full localIk := by
        dsimp only [IdentityKeyAt, PublicKeyAt]
        rw [leBytes32_word32_exact (by simp [hlb32]), leBytes64_word64_exact hl2,
            leBytes64_word64_exact hl3, leBytes64_word64_exact hl4]
        refine pure_sepConj_intro_left (ab0_off_bound hab (off := 1252) (len := 32) (by omega)) ?_
        have hb31 : [l5] = lb.drop 31 := by
          rw [← List.take_of_length_le (show (lb.drop 31).length ≤ 1 by simp [hlb32])]
          exact (list_take1_drop lb 31 0#8 (by omega)).symm
        have hcat : lb.take 3 ++ (lb.drop 3).take 4 ++ l2 ++ l3 ++ l4 ++ [l5] = lb := by
          rw [hb31]; dsimp only [l2, l3, l4]; simp only [List.append_assoc]
          rw [show lb.drop 31 = (lb.drop 23).drop 8 by simp [List.drop_drop], List.take_append_drop,
              show lb.drop 23 = (lb.drop 15).drop 8 by simp [List.drop_drop], List.take_append_drop,
              show lb.drop 15 = (lb.drop 7).drop 8 by simp [List.drop_drop], List.take_append_drop,
              show lb.drop 7 = (lb.drop 3).drop 4 by simp [List.drop_drop], List.take_append_drop,
              List.take_append_drop]
        rw [ptsTo_join_step (by simp [hlb32]) (by simp [hlb32]),
            ptsTo_join_step (by simp [hlb32]) (by simp [hlb32, hl2]),
            ptsTo_join_step (by simp [hlb32, hl2]) (by simp [hlb32, hl2, hl3]),
            ptsTo_join_step (by simp [hlb32, hl2, hl3]) (by simp [hlb32, hl2, hl3, hl4]),
            ptsTo_join_step (by simp [hlb32, hl2, hl3, hl4]) (by simp [hlb32, hl2, hl3, hl4]), hcat]
        exact Entails.rfl
      rw [show BitVec.ofNat 64 (1252 + 3) = 1255#64 from rfl,
          show BitVec.ofNat 64 (1252 + 7) = 1259#64 from rfl,
          show BitVec.ofNat 64 (1252 + 15) = 1267#64 from rfl,
          show BitVec.ofNat 64 (1252 + 23) = 1275#64 from rfl]
      iCombine h1252_3 hu1255_4 hu1259_8 hu1267 hu1275 hu1283_1 as hlikParts
      iDestruct (hpack_lik) with [hlikParts] as hlikAt1252
      td_call_sret 10, 1, 0, sessionStateRemoteIkSpec,
        (E.pext.session_state_remote_ik_ok (ab 0 + 372#64) statePtr .full sd)
      iSplitL [hu372_56 hstate]
      · iSplit; · exact ⟨rfl, rfl, ab0_align8 hab (by decide) (by omega),
          ab0_off_bound hab (off := 372) (len := 56) (by omega), hrik_len⟩
        iFrame
      · iIntros [hremRes hstate]
        simp only [hrem_ne, Bool.false_eq_true, ↓reduceIte, hrem_ok, Except.map]
        have heval_eq : evalIsSelfSend sd recipientName senderName =
            isSameAccountBool localIk recipientName remoteIk senderName := by
          unfold evalIsSelfSend; rw [hloc_ok]; dsimp only
          simp only [hrem_ne, Bool.false_eq_true, ↓reduceIte, hrem_ok]
        dsimp only [RemoteIkResultOwn]
        iDestruct hremRes as ⟨%pad22, [%hp22 ht0 ht1 hrik hpad22]⟩
        dsimp only [ptsToU8]; wp_steps; wp_branch hne
        · iApply (td_blk6_some_ok E ab retPost tailPost hab statePtr sretPtr smPtr
            (BitVec.zeroExtend 64 (sessType.truncate 32)) receiverPtr
            (BitVec.zeroExtend 64 (msgTypeV.truncate 32)) senderPtr dqS dqR localIk remoteIk
            senderName senderDev32 recipientName recipientDev32)
          dsimp only [RemoteIkResultOwn, ptsToU64, ptsToU8]
          iFrame
          iSplitL [ht0 ht1 hrik hpad22]
          · iExists pad22; iSplit; · exact hp22
            rw [ab_add (ab 0) (a := 372) (b := 1) (c := 373) rfl, ab_add (ab 0) (a := 372) (b := 2) (c := 374) rfl,
                ab_add (ab 0) (a := 372) (b := 34) (c := 406) rfl,
                show BitVec.ofNat 64 (372 + 1) = 373#64 from rfl, show BitVec.ofNat 64 (372 + 2) = 374#64 from rfl,
                show BitVec.ofNat 64 (372 + 34) = 406#64 from rfl]
            iFrame
          · iIntros %sw %hsw [hu0 hsender hu28All hsAddr hrAddr]
            iSpecialize hk8 with sw; iApply hk8
            iSplit; · rw [heval_eq]; exact hsw
            iFrame
        · exfalso; revert hne; decide

theorem td_blk30_some_ok (sretPtr statePtr smPtr msgType32 ckMid4 : BitVec 64)
    (dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1 : List (BitVec 8)) (recvCk : ChainKey) (sm : SignalMessage) (pa sa : Nat)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey
      oldSc.ratchetKey.privateKey = .ok (rk1, recvCk)) :
    (ctx ∗ TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗ ptsToUninit (ab 0 + 292#64) 1088 ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ m.Heap pa sa ∗
      (∀ₛ (pa1 sa1 : Nat),
        ⌜pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
        (TdTrMid m.Block (ab 0) tr oldSc rk1 recvCk ∗ ptsToUninit (ab 0 + 444#64) 936 ∗
          PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ m.Heap pa1 sa1) -∗
        tdWp pl m pops ab retPost tailPost 45 [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr])) ⊢
    tdWp pl m pops ab retPost tailPost 30
      [.i64 smPtr, .i64 msgType32, .i64 ckMid4, .i64 sretPtr, .i64 statePtr] := by
  iStart as [#hctx htr hu292 hsmPk hheap hk45]
  td_hide hk45 [hk45]
  iDestruct (unfold_tr_someSc_ab0 m.Block (ab 0) tr oldSc hsc) with [htr] as
    ⟨%pad, [%hpad hrcs htag hpk hsk0 hsk1 hck hrk0 hrk1 hmfj hpc hpad hpqr hlik hrik]⟩
  wp_steps; wp_branch hne
  · exfalso; revert hne; decide
  · let skBs := oldSc.ratchetKey.privateKey.bytes.toList
    let rkBs := keyToBytes32 tr.ratchet.rootKey
    have hsk32 : skBs.length = 32 := oldSc.ratchetKey.privateKey.bytes.toList_length
    have hrk32 : rkBs.length = 32 := by simp [rkBs, keyToBytes32]
    have hsk_t : (skBs.take 16).length = 16 := by simp [hsk32]
    have hsk_d : (skBs.drop 16).length = 16 := by simp [hsk32]
    have hrk_t : (rkBs.take 16).length = 16 := by simp [hrk32]
    have hrk_d : (rkBs.drop 16).length = 16 := by simp [hrk32]
    iDestruct (u_split_l (ab 0), 292, [80, 72, 440, 16, 16, 16, 16, 432]) with [hu292] as
      [hu292a hu372_72 hu444_440 hu884 hu900 hu916 hu932 hu948]
    wp_steps
    td_stq 884, 900, [hu884 hu900]
    td_stq 916, 932, [hu916 hu932]
    td_w128 hu884, hsk_t; td_w128 hu900, hsk_d
    td_w128 hu916, hrk_t; td_w128 hu932, hrk_d
    iCombine hu884 hu900 as h884_32; iCombine hu916 hu932 as h916_32
    iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by rw [hsk_t]; bv_omega) (by rw [hsk_t, hsk_d]; omega), List.take_append_drop])) with [h884_32] as h884_32
    iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by rw [hrk_t]; bv_omega) (by rw [hrk_t, hrk_d]; omega), List.take_append_drop])) with [h916_32] as h916_32
    have hpriv : ptsTo (ab 0 + 884#64) .full skBs ⊢ PrivateKeyAt (ab 0 + 884#64) .full oldSc.ratchetKey.privateKey :=
      pure_sepConj_intro_left (ab0_off_bound hab (off := 884) (len := 32) (by omega)) Entails.rfl
    iDestruct (hpriv) with [h884_32] as h884_priv
    td_hide hFrm30 [hrcs htag hpk hsk0 hsk1 hck hrk0 hrk1 hmfj hpc hpad hpqr hlik hrik hu292a hu444_440 hu948 hk45]
    td_call_sret 12, 3, 0, rootKeyCreateChainSpec,
      (E.pext.root_key_create_chain_ok (ab 0 + 372#64) (ab 0 + 916#64) (smPtr + 0x38#64)
        (ab 0 + 884#64) .full dqSm .full rkBs sm.senderRatchetKey oldSc.ratchetKey.privateKey pa sa)
    iSplitL [hu372_72 h916_32 hsmPk h884_priv hheap]
    · iSplit; · exact ⟨rfl, rfl, rfl, rfl, ab0_off_ne_zero hab (off := 916) (by omega), hrk32,
        ab0_off_bound hab (off := 916) (len := 32) (by omega),
        by have h8 := ab0_align8 hab (off := 372) (by decide) (by omega); omega,
        ab0_off_bound hab (off := 372) (len := 72) (by omega), hpa, hsa⟩
      iFrame
    · iIntros ⟨%pa1, %sa1, [%hpa1s hccRes h916_32 hsmPk h884_priv hheap]⟩
      td_unhide hFrm30 [hrcs htag hpk hsk0 hsk1 hck hrk0 hrk1 hmfj hpc hpad hpqr hlik hrik hu292a hu444_440 hu948 hk45]
      dsimp only [PrivateKeyAt]; iDestruct h884_priv as [%_h884b h884_32]
      td_recl 32, hsk32, h884_32, hr884; td_recl 32, hrk32, h916_32, hr916
      td_merge 444, [440, 32, 32, 432], [hu444_440 hr884 hr916 hu948], hu444_936
      rw [hcc1]; dsimp only [CreateChainResultOwn, ptsToU32]
      iDestruct hccRes as [%hccP hcct hcrk hcck]
      wp_steps; wp_branch hbit
      · td_recl 4, hpad, hpad, hpadu
        iCombine hrk0 hrk1 as hz32p
        iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by simp [leBytes128, leBytes64]) (by decide)]; rfl :
          (ptsTo (ab 0 + 156#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 172#64) .full (leBytes128 0#128)) =
          ptsTo (ab 0 + 156#64) .full (List.replicate 32 0#8))) with [hz32p] as hz32p
        iCombine hsk0 hsk1 as hsk32p
        iDestruct (Entails.of_eq (by rw [ptsTo_join_step (by rw [hsk_t]; bv_omega) (by rw [hsk_t, hsk_d]; omega), List.take_append_drop])) with [hsk32p] as hsk32p
        td_unhide hk45 [hk45]; iSpecialize hk45 with pa1; iSpecialize hk45 with sa1
        iApply hk45; iSplit; · exact ⟨by omega, by omega⟩
        dsimp only [TdTrMid, OptSenderChainAt, KeyPairAt, PrivateKeyAt, CreateChainResultOwn, ptsToU32]
        rw [ab_add (ab 0) (a := 52) (b := 4) (c := 56), ab_add (ab 0) (a := 56) (b := 32) (c := 88),
            ab_add (ab 0) (a := 52) (b := 68) (c := 120), ab_add (ab 0) (a := 372) (b := 4) (c := 376),
            ab_add (ab 0) (a := 372) (b := 36) (c := 408),
            show BitVec.ofNat 64 (372 + 4) = 376#64 from rfl,
            show BitVec.ofNat 64 (372 + 36) = 408#64 from rfl]
        iSplitR [hu444_936 hsmPk hheap]
        · iFrame
          iSplit; · exact ab0_off_bound hab (off := 52) (len := 104) (by omega)
          iSplitL []
          · iSplit; · exact ab0_off_bound hab (off := 56) (len := 64) (by omega)
            iPureIntro; exact ab0_off_bound hab (off := 88) (len := 32) (by omega)
          · iPureIntro; exact hccP
        · iFrame
      · exfalso; revert hbit; decide

theorem td_blk22_none_ok (receiverPtr smPtr msgType32 sretPtr statePtr : BitVec 64)
    (dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1 : List (BitVec 8)) (recvCk : ChainKey) (sm : SignalMessage)
    (tail36 : List (BitVec 8)) (pa sa : Nat)
    (ht36 : tail36.length = 36) (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey
      oldSc.ratchetKey.privateKey = .ok (rk1, recvCk)) :
    (ctx ∗ ptsToUninit (ab 0) 12 ∗ TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr ∗
      ptsToUninit (ab 0 + 292#64) 80 ∗ ptsToU32 (ab 0 + 372#64) .full 0#32 ∗
      ptsTo (ab 0 + 376#64) .full tail36 ∗ ptsToUninit (ab 0 + 412#64) 968 ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ m.Heap pa sa ∗
      (∀ₛ (pa1 sa1 : Nat),
        ⌜pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
        (ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
          TdTrMid m.Block (ab 0) tr oldSc rk1 recvCk ∗ ptsToUninit (ab 0 + 444#64) 936 ∗
          PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗ m.Heap pa1 sa1) -∗
        tdWp pl m pops ab retPost tailPost 45 [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr])) ⊢
    tdWp pl m pops ab retPost tailPost 22
      [.i64 receiverPtr, .i64 (BitVec.zeroExtend 64 0#32), .i64 smPtr, .i64 msgType32,
       .i64 sretPtr, .i64 statePtr] := by
  iStart as [#hctx hu0_12 htr hu292 htag htail36 hu412_968 hsmPk hheap hk45]
  dsimp only [ptsToU32]
  iDestruct (u_split_ab0 (m := 4) (n := 8)) with [hu0_12] as [hu0_4 hu4_8]
  iDestruct (u_split_l (ab 0), 412, [456, 16, 496]) with [hu412_968] as [hu412a hu868 hu884]
  let t0 := tail36.take 4; let t1 := (tail36.drop 4).take 8
  let t2 := (tail36.drop 12).take 4; let t3 := (tail36.drop 16).take 4; let t4 := tail36.drop 20
  have ht0 : t0.length = 4 := by simp [t0, ht36]
  have ht1 : t1.length = 8 := by simp [t1, ht36]
  have ht2 : t2.length = 4 := by simp [t2, ht36]
  have ht3 : t3.length = 4 := by simp [t3, ht36]
  have ht4 : t4.length = 16 := by simp [t4, ht36]
  have hsp36 : ptsTo (ab 0 + 376#64) .full tail36 =
      (ptsTo (ab 0 + 376#64) .full t0 ∗ ptsTo (ab 0 + 380#64) .full t1 ∗
        ptsTo (ab 0 + 388#64) .full t2 ∗ ptsTo (ab 0 + 392#64) .full t3 ∗
        ptsTo (ab 0 + 396#64) .full t4) := by
    rw [ptsTo_split2 (bs := tail36) (n := 4) (by omega) (by omega),
        ptsTo_split2 (bs := tail36.drop 4) (n := 8) (by simp [ht36]) (by simp [ht36]),
        ptsTo_split2 (bs := (tail36.drop 4).drop 8) (n := 4) (by simp [ht36]) (by simp [ht36]),
        ptsTo_split2 (bs := ((tail36.drop 4).drop 8).drop 4) (n := 4) (by simp [ht36]) (by simp [ht36])]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]; rfl
  rw [hsp36]; iDestruct htail36 as [ht0p ht1p ht2p ht3p ht4p]
  wp_steps; wp_branch hne1
  · td_rec 4, htag, hr372
    td_recl 4, ht0, ht0p, hr376; td_recl 8, ht1, ht1p, hr380
    td_recl 4, ht2, ht2p, hr388; td_recl 4, ht3, ht3p, hr392
    td_recl 16, ht4, ht4p, hr396; td_rec 16, hu868, hr868
    td_merge 292, [80, 4, 4, 8, 4, 4, 16, 456, 16, 496],
      [hu292 hr372 hr376 hr380 hr388 hr392 hr396 hu412a hr868 hu884], hu292_1088
    iApply (td_blk30_some_ok E ab retPost tailPost hab sretPtr statePtr smPtr msgType32
      (BitVec.zeroExtend 64 (word32OfBytesLE t3 0)) dqSm tr oldSc rk1 recvCk sm pa sa hsc hpa hsa hcc1)
    iFrame
    iIntros %pa1 %sa1 %hpa1 hpre45
    iSpecialize hk45 with pa1; iSpecialize hk45 with sa1
    iApply hk45; iSplit; · exact hpa1
    dsimp only [ptsToU64]; iFrame
  · exfalso; revert hne1; decide

theorem td_blk9_ok (w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr : BitVec 64)
    (dqSm : Dfrac) (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1 : List (BitVec 8)) (recvCk : ChainKey) (tr256 : List (BitVec 8))
    (sm : SignalMessage) (pa sa : Nat) (htr256 : tr256.length = 256)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa)
    (hfind_none : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey
      oldSc.ratchetKey.privateKey = .ok (rk1, recvCk)) :
    (ctx ∗ ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 28#64) 344 ∗ ptsToUninit (ab 0 + 372#64) 56 ∗
      ptsTo (ab 0 + 428#64) .full (tr256.drop 48) ∗ ptsToUninit (ab 0 + 636#64) 616 ∗
      ptsTo (ab 0 + 1252#64) .full (tr256.take 16) ∗
      ptsTo (ab 0 + 1268#64) .full ((tr256.drop 16).take 16) ∗
      ptsTo (ab 0 + 1284#64) .full ((tr256.drop 32).take 16) ∗ ptsToUninit (ab 0 + 1300#64) 80 ∗
      ((ptsToU64 (ab 0 + 28#64) .full w0 ∗ ptsTo (ab 0 + 36#64) .full tr256) -∗
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr) ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗ m.Heap pa sa ∗
      (∀ₛ (pa1 sa1 : Nat),
        ⌜pa - pops.callPhys ≤ pa1 ∧ sa - pops.callSlots ≤ sa1⌝ -∗
        (ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
          ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
          ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          TdTrMid m.Block (ab 0) tr oldSc rk1 recvCk ∗ ptsToUninit (ab 0 + 444#64) 936 ∗
          PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
          ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗ m.Heap pa1 sa1) -∗
        tdWp pl m pops ab retPost tailPost 45 [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr])) ⊢
    tdWp pl m pops ab retPost tailPost 9
      [.i64 w0, .i64 smPtr, .i64 sessType32, .i64 receiverPtr, .i64 msgType32, .i64 sretPtr, .i64 statePtr] := by
  iStart as [#hctx hu0 hsender hu28 hu372 h428 hu636 hc0p hc1p hc2p hu1300 hwandTr hsmPk hsmCnt hheap hk45]
  iDestruct (Entails.of_eq (ptsTo_split_208_16_ab0 (ab 0) tr256 htr256)) with [h428] as
    [hc3p hc4p hc5p hc6p hc7p hc8p hc9p hc10p hc11p hc12p hc13p hc14p hc15p]
  dsimp only [ptsToU64, ptsToU32]
  iDestruct (u_split_l0 (ab 0), [12, 4, 4]) with [hu0] as [hu0_12 hu12 hu16]
  iDestruct (u_split_l (ab 0), 28, [8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 80]) with [hu28] as
    [hd28 hd36 hd52 hd68 hd84 hd100 hd116 hd132 hd148 hd164 hd180 hd196 hd212 hd228 hd244 hd260 hd276 hu292]
  iDestruct (u_split_l (ab 0), 636, [8, 8, 4, 1, 595]) with [hu636] as [hu636a hu644 hu652 hu656 hu657]
  have hcl : ∀ k, k + 16 ≤ 256 → ((tr256.drop k).take 16).length = 16 := fun k hk => by simp [htr256]; omega
  have hc0l : (tr256.take 16).length = 16 := by simp [htr256]
  have hc1l := hcl 16 (by decide); have hc2l := hcl 32 (by decide)
  have hc6l := hcl 96 (by decide); have hc7l := hcl 112 (by decide)
  wp_block
  refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (Entails.of_eq (congrArg (fun ops =>
      VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit (tdCfg pl m pops) ab ops _ _) blk9_ops_split.symm)) ?_
  iApply (td_wpOps_append blk9_ops_a (blk9_ops_b ++ blk9_ops_c))
  iApply (td_blk9_part1 (m := m) (pops := pops) ab w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr
    ((tr256.drop 48).take 16) ((tr256.drop 192).take 16) ((tr256.drop 208).take 16)
    ((tr256.drop 224).take 16) (tr256.drop 240)
    (hcl 48 (by decide)) (hcl 192 (by decide)) (hcl 208 (by decide)) (hcl 224 (by decide)) (by simp [htr256]))
  iFrame; iIntros [hsender hd28 hd228 hd244 hd260 hc3p hc12p hc13p hc14p hc15p]
  iApply (td_wpOps_append blk9_ops_b blk9_ops_c)
  iApply (td_blk9_part2 (m := m) (pops := pops) ab w0 smPtr sessType32 receiverPtr msgType32 sretPtr statePtr senderPtr
    dqSm sm.counter (word128OfBytesLE ((tr256.drop 48).take 16) 0) (word128OfBytesLE ((tr256.drop 192).take 16) 0)
    (word128OfBytesLE ((tr256.drop 208).take 16) 0) (word128OfBytesLE ((tr256.drop 224).take 16) 0)
    (word128OfBytesLE (tr256.drop 240) 0)
    ((tr256.drop 64).take 16) ((tr256.drop 80).take 16) ((tr256.drop 128).take 16)
    ((tr256.drop 144).take 16) ((tr256.drop 160).take 16) ((tr256.drop 176).take 16)
    (hcl 64 (by decide)) (hcl 80 (by decide)) (hcl 128 (by decide))
    (hcl 144 (by decide)) (hcl 160 (by decide)) (hcl 176 (by decide)))
  iFrame; iIntros [hd164 hd180 hd196 hd212 hd276 hc4p hc5p hc8p hc9p hc10p hc11p hu644 hsmCnt]
  td_hide hS9 [hu0_12 hu16 hsender hd28 hd164 hd180 hd196 hd212 hd228 hd244 hd260 hd276 hu292 hu372
    hc3p hc4p hc5p hc8p hc9p hc10p hc11p hc12p hc13p hc14p hc15p hu636a hu644 hu652 hu657
    hu1300 hwandTr hsmPk hsmCnt hheap hk45]
  unfold blk9_ops_c; dsimp only [blk9_env2, List.cons_append, List.nil_append]
  td_stq 100, 116, [hd100 hd116]
  td_stq 132, 148, [hd132 hd148]
  td_ldq 1252, 1268, hc0l, hc1l, [hc0p hc1p]
  td_stq 36, 52, [hd36 hd52]
  td_stq 68, 84, [hd68 hd84]
  td_unhide hS9 [hu0_12 hu16 hsender hd28 hd164 hd180 hd196 hd212 hd228 hd244 hd260 hd276 hu292 hu372
    hc3p hc4p hc5p hc8p hc9p hc10p hc11p hc12p hc13p hc14p hc15p hu636a hu644 hu652 hu657
    hu1300 hwandTr hsmPk hsmCnt hheap hk45]
  iCombine hd36 hd52 hd68 hd84 hd100 hd116 hd132 hd148 hd164 hd180 hd196 hd212 hd228 hd244 hd260 hd276 as h256p
  iDestruct (ptsTo_join_256_16L_w128_ab0 (ab 0) tr256 htr256) with [h256p] as h256p
  iCombine hd28 h256p as htrIn; iApplyWand hwandTr htrIn as htr
  iDestruct (u_split_ab (p := ab 0) (off := 372) (k := 56) (m := 40) (n := 16) (off2 := 412) rfl rfl) with [hu372] as [hu372_40 hu412_16]
  iCombine hc14p hc15p as h428_j; iCombine hc13p h428_j as h428_j; iCombine hc12p h428_j as h428_j
  iCombine hc11p h428_j as h428_j; iCombine hc10p h428_j as h428_j; iCombine hc9p h428_j as h428_j
  iCombine hc8p h428_j as h428_j; iCombine hc7p h428_j as h428_j; iCombine hc6p h428_j as h428_j
  iCombine hc5p h428_j as h428_j; iCombine hc4p h428_j as h428_j; iCombine hc3p h428_j as h428_j
  iDestruct (Entails.of_eq (ptsTo_split_208_16_ab0 (ab 0) tr256 htr256).symm) with [h428_j] as h428_208
  td_recl 208, (by simp [htr256] : (tr256.drop 48).length = 208), h428_208, hr428
  td_rec 8, hu644, hr644; td_rec 1, hu656, hr656
  td_recl 16, hc0l, hc0p, hr1252; td_recl 16, hc1l, hc1p, hr1268; td_recl 16, hc2l, hc2p, hr1284
  td_merge 412, [16, 208, 8, 8, 4, 1, 595, 16, 16, 16, 80],
    [hu412_16 hr428 hu636a hr644 hu652 hr656 hu657 hr1252 hr1268 hr1284 hu1300], hu412_968
  dsimp only [TripleRatchetOwn]; iDestruct htr as [%hb264 hrs hpqr hlik hrik]
  td_hide hFrm9 [hu0_12 hu12 hu16 hsender hu292 hu412_968 hpqr hlik hrik hsmCnt hheap hk45]
  td_call_sret 8, 2, 0, ratchetFindRecvChainKeySpec,
    (E.pext.ratchet_find_recv_ck_ok (ab 0 + 372#64) (ab 0 + 28#64) (smPtr + 0x38#64) .full dqSm
      tr.ratchet sm.senderRatchetKey)
  iSplitL [hu372_40 hrs hsmPk]
  · iSplit; · exact ⟨rfl, rfl, rfl, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 40) (by omega)⟩
    iFrame
  · iIntros [hfindRes hrs hsmPk]
    td_unhide hFrm9 [hu0_12 hu12 hu16 hsender hu292 hu412_968 hpqr hlik hrik hsmCnt hheap hk45]
    have hrepack_tr : (((RatchetStateOwn m.Block (ab 0 + 28#64) .full tr.ratchet ∗
        RustVecU8Own m.Block (ab 0 + 28#64 + 176#64) .full tr.pqrState) ∗
        IdentityKeyAt (ab 0 + 28#64 + 200#64) .full tr.localIdentityKey) ∗
        IdentityKeyAt (ab 0 + 28#64 + 232#64) .full tr.remoteIdentityKey) ⊢
        TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr := by
      dsimp only [TripleRatchetOwn]; simp only [sepConj_assoc]; exact pure_sepConj_intro_left hb264 Entails.rfl
    iCombine hrs hpqr hlik hrik as htrParts; iDestruct (hrepack_tr) with [htrParts] as htr
    rw [hfind_none]; dsimp only [FindRecvChainKeyResultOwn, ptsToU32]
    iDestruct hfindRes as ⟨%tail36, [%ht36P htag htail36]⟩
    td_ab htail36, 372, 4, 376
    wp_steps; wp_branch hne
    · iApply (td_blk22_none_ok E ab retPost tailPost hab receiverPtr smPtr msgType32 sretPtr statePtr
        dqSm tr oldSc rk1 recvCk sm tail36 pa sa ht36P.2 hpa hsa hsc hcc1)
      dsimp only [ptsToU32]; iFrame
      iIntros %pa1 %sa1 %hpa1 hpre45
      iSpecialize hk45 with pa1; iSpecialize hk45 with sa1
      iApply hk45; iSplit; · exact hpa1
      dsimp only [ptsToU64, ptsToU32]; iFrame
    · exfalso; revert hne; decide

theorem td_blk8_to_24_45_ok (statePtr selfW sretPtr smPtr sessType32 receiverPtr msgType32 senderPtr : BitVec 64)
    (dqSm : Dfrac) (sd : ProtoSessionData) (selfS : Bool)
    (tr : TripleRatchet (List (BitVec 8))) (oldSc : SenderChain)
    (rk1 : List (BitVec 8)) (recvCk : ChainKey) (sm : SignalMessage) (pa sa : Nat)
    (hself : (selfW.truncate 32 != 0#32) = selfS)
    (hpa : 2 * pops.callPhys ≤ pa) (hsa : 2 * pops.callSlots ≤ sa)
    (hrc_ex : (∃ tr, pops.trExtract sd selfS = .ok tr) →
      ∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain)
    (htr : pops.trExtract sd selfS = .ok tr)
    (hfind_none : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption = some none)
    (hsc : tr.ratchet.senderChain = some oldSc)
    (hcc1 : pops.createChainEval (keyToBytes32 tr.ratchet.rootKey) sm.senderRatchetKey
      oldSc.ratchetKey.privateKey = .ok (rk1, recvCk)) :
    (ctx ∗ ptsToUninit (ab 0) 20 ∗ ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
      ptsToUninit (ab 0 + 28#64) 1352 ∗ SessionStructureOwn m.Block statePtr .full sd ∗
      PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗ m.Heap pa sa ∗
      (∀ₛ (pa2 sa2 : Nat),
        ⌜pa - 2 * pops.callPhys ≤ pa2 ∧ sa - 2 * pops.callSlots ≤ sa2⌝ -∗
        (ptsToUninit (ab 0) 4 ∗ ptsToU64 (ab 0 + 4#64) .full receiverPtr ∗
          ptsToU32 (ab 0 + 12#64) .full sm.counter ∗ ptsToUninit (ab 0 + 16#64) 4 ∗
          ptsToU64 (ab 0 + 20#64) .full senderPtr ∗
          TdTrMid m.Block (ab 0) tr oldSc rk1 recvCk ∗ ptsToUninit (ab 0 + 444#64) 936 ∗
          SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗
          PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
          ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗ m.Heap pa2 sa2) -∗
        tdWp pl m pops ab retPost tailPost 45 [.i64 msgType32, .i64 smPtr, .i64 sretPtr, .i64 statePtr])) ⊢
    tdWp pl m pops ab retPost tailPost 8
      [.i64 statePtr, .i64 selfW, .i64 sretPtr, .i64 smPtr, .i64 sessType32, .i64 receiverPtr, .i64 msgType32] := by
  iStart as [#hctx hu0 hsender hu28 hstate hsmPk hsmCnt hheap hk45]
  iDestruct (u_split_l (ab 0), 28, [344, 264, 616, 16, 16, 16, 80]) with [hu28] as
    [hu28_344 hu372_264 hu636 hu1252 hu1268 hu1284 hu1300]
  wp_steps
  td_call_sret 15, 2, 0, trFromSessionStateSpec,
    (E.pext.tr_from_session_ok (ab 0 + 372#64) statePtr sd selfS pa sa hrc_ex)
  iSplitL [hu372_264 hstate hheap]
  · iSplit; · exact ⟨rfl, rfl, hself, ab0_align8 hab (by decide) (by omega),
      ab0_off_bound hab (off := 372) (len := 264) (by omega), by omega, by omega⟩
    iFrame
  · iIntros ⟨%pa1, %sa1, [%hpa1s htrRes hstate hheap]⟩
    rw [htr]; dsimp only [TripleRatchetResultOwn]
    iDestruct (reloc_tripleRatchet_word0 m.Block tr (ab 0 + 372#64) (ab 0 + 28#64)
      (ab0_off_bound hab (off := 28) (len := 264) (by omega))) with [htrRes] as
      ⟨%w0, %tr256, [%htrP hw0 htr256p hwandTr]⟩
    rcases htrP with ⟨hw0_ne, htr256⟩
    have hsp48 : ptsTo (ab 0 + 380#64) .full tr256 =
        (ptsTo (ab 0 + 380#64) .full (tr256.take 16) ∗
          ptsTo (ab 0 + 396#64) .full ((tr256.drop 16).take 16) ∗
          ptsTo (ab 0 + 412#64) .full ((tr256.drop 32).take 16) ∗
          ptsTo (ab 0 + 428#64) .full (tr256.drop 48)) := by
      rw [ptsTo_split2 (bs := tr256) (n := 16) (by omega) (by omega),
          ptsTo_split2 (bs := tr256.drop 16) (n := 16) (by simp [htr256]) (by simp [htr256]),
          ptsTo_split2 (bs := (tr256.drop 16).drop 16) (n := 16) (by simp [htr256]) (by simp [htr256])]
      simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]
    td_ab htr256p, 372, 8, 380
    iDestruct (Entails.of_eq hsp48) with [htr256p] as [hc0p hc1p hc2p h428]
    have hc0l : (tr256.take 16).length = 16 := by simp [htr256]
    have hc1l : ((tr256.drop 16).take 16).length = 16 := by simp [htr256]
    have hc2l : ((tr256.drop 32).take 16).length = 16 := by simp [htr256]
    dsimp only [ptsToU64]; wp_steps
    td_stq 1252, 1268, [hu1252 hu1268]
    td_w128 hu1252, hc0l; td_w128 hu1268, hc1l; td_w128 hu1284, hc2l
    wp_branch heq
    · exfalso; simp [ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry] at heq
      exact hw0_ne (by dsimp only [vecNoneNicheWord]; bv_omega)
    · td_rec 8, hw0, hr372
      td_recl 16, hc0l, hc0p, hr380; td_recl 16, hc1l, hc1p, hr396; td_recl 16, hc2l, hc2p, hr412
      td_merge 372, [8, 16, 16, 16], [hr372 hr380 hr396 hr412], hu372_56
      iApply (td_blk9_ok E ab retPost tailPost hab w0 smPtr sessType32 receiverPtr msgType32 sretPtr
        statePtr senderPtr dqSm tr oldSc rk1 recvCk tr256 sm pa1 sa1 htr256 (by omega) (by omega)
        hfind_none hsc hcc1)
      iDestruct (Entails.of_eq (congrArg (fun off =>
          (ptsToU64 (ab 0 + 28#64) .full w0 ∗ ptsTo (ab 0 + off) .full tr256) -∗
          TripleRatchetOwn m.Block (ab 0 + 28#64) .full tr)
        (show BitVec.ofNat 64 (28 + 8) = 36#64 from rfl))) with [hwandTr] as hwandTr
      dsimp only [ptsToU64]; iFrame
      iIntros %pa2 %sa2 %hpa2 hpre45
      iSpecialize hk45 with pa2; iSpecialize hk45 with sa2
      iApply hk45; iSplit; · exact ⟨by omega, by omega⟩
      iFrame

end Blocks

end BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1
