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
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Wire.Spec
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps
public import LibsignalBinary.Proofs.Cli.SpqrSend1a
public import LibsignalBinary.Proofs.Cli.Stores1
public import LibsignalBinary.Proofs.Cli.MainExecStartup1
public import LibsignalBinary.Proofs.Cli.MainExecStartup2
public import LibsignalBinary.Proofs.Cli.MainExecStartup
public import LibsignalBinary.Proofs.Cli.MainDeps
public import LibsignalBinary.Proofs.Cli.LinkBudgets
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
public import LibsignalBinary.Proofs.Cli.LinkExtProtocol
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrSend
public import BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant
public import BugInjection.Proofs.Computational.Tier1a.Bug18ChainKey
public import BugInjection.Proofs.Computational.Tier1a.WrongReceiverNew
public import BugInjection.Proofs.Computational.Tier1a.WrongSenderNew
public import BugInjection.Proofs.Computational.Tier1a.SendMutPure
public import BugInjection.Proofs.Computational.Tier1a.SignalMsgNewWiring
public import BugInjection.Proofs.Computational.Tier1a.SingleCallExec
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.CoreKeysAddr
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsProst1
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5
import LibsignalBinary.Proofs.Protocol.PoolAlloc4d
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Cli.SpqrSend
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure
import LibsignalBinary.Proofs.Cli.MainBridge8
import GeneratedLean.ProtocolAtoms
import BugInjection.Proofs.Computational.Tier1a.SessionDecode
import BugInjection.Proofs.Computational.Tier1a.WrongReceiverNewDecomp
import BugInjection.Proofs.Computational.Tier1a.WrongSenderNewDecomp

/-!
# Generalized Zero-Excuse `OtrMutOps` `send` Driver (`OtrMutSendDriver`)

Image-free whole-process `.gib2` `send` driver over `OtrEncryptMutant` and
`SingleCallExec.aliceSt0_send_gib2_core`, serving `Natural/Bug18`,
`Historical/WrongReceiverUks`, and `Historical/WrongSenderUks`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.OtrMutSendDriver

open Arm64 AtomSep CryptoGames.LibsignalSession CryptoVerification.E2E
  CryptoVerification.SignalSession LibsignalBinary.Proofs.LinkBase
  LibsignalBinary.Proofs.Protocol.RatchetCoreCtx LibsignalBinary.Proofs.Cli.LinkBudgets
  BugInjection.Proofs.Computational.Tier1a.OtrEncryptMutant
  BugInjection.Proofs.Computational.Tier1a.Bug18ChainKey
  BugInjection.Proofs.Computational.Tier1a.SendMutPure
  BugInjection.Proofs.Computational.Tier1a.SingleCallExec
  BugInjection.Proofs.Computational.Tier1a.Witnesses
open Arm64.Process (ElfImage ProcessOutcome STACK_BASE_MIN bytesOfString initFsState)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom memcpyUninitSpec)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (
  rdlAllocSpec rustAllocSym rustDeallocSym rustNoAllocShimSpec rustNoAllocShimSym)
open CryptoGames.AES256 (aes256Enc)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.Ratchet (chainHmac chainKeySeed)
open CryptoVerification.LibsignalSpqrV1 (
  Send sendPanicsB sendPanicsPureB spqrDeps spqrHkdfWith spqrV1)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  mlkem768Incremental_encaps1Total)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  CliPanicLocContracts PANIC_HOOK_STACK PanicConstLocationCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCodecsCtx maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  OutgoingTripleRatchetOwn ProtoSessionData RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  publicKeySerializeSpec publicKeySerializeSym public_key_serialize_sym_ok)
open LibsignalBinary.Proofs.Protocol.CoreKeysAddr (service_id_parse_sym_ok)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmac_sha256_atom_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostEncodeVarintCapSpec prostEncodeVarintVecAtom)
open LibsignalBinary.Proofs.Protocol.CodecsProst1 (
  prost_encode_varint_cap_code_ok)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  encLenWireSignalMessageAtom wireSignalMessageEncodedLenSpec
  wire_signal_message_encoded_len_ctx_ok)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (
  computeMacAtom computeMacSpec compute_mac_atom_of_code_ok)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5c (smNewStackNeed)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5 (signal_message_new_valid_sym_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4d (abiCallOk_conseq)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (TopStateTight)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresDirPutCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliHwStorageInv addressTextBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyOtrProto)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps coinsTapePad)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  CliSpqrSendLoadedCtx CliSpqrSendPlacement chainKeyMessageKeysSym
  chainKeyNextChainKeySym otrEncryptCoinsAtom signalMessageNewSym spqrSendCoinsAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendBudgets CliSpqrSendExtDeps OtrValidAddrs spqrSendCoinsSpec)
open LibsignalBinary.Proofs.Cli.SpqrSend1a (chainKeyNextChainKeyPanicSpec)
open LibsignalBinary.Proofs.Cli.SpqrSend (
  spqrSendPhysNeed spqrSendSlotsNeed spqrSendStackNeed
  spqr_send_coins_ok spqr_send_coins_panic)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure (
  ctext_length_eq_outLen otrEncryptPhysNeed otrEncryptSlotsNeed)
open LibsignalBinary.Proofs.Cli.Stores1 (CliStoresTraitSymPlacement)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunEval)
open LibsignalBinary.Proofs.Cli.MainExecDefs (commitStoresEntries)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortPre CliAbortTidEnv CliMainStartupCtx)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliMkMallocngGib2)
open LibsignalBinary.Proofs.Cli.MainDeps (
  concreteStoresSpqrOps hrmStackMax otrEncryptStackNeed_le_max)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement cliExtMal_gib2_of_nonProtocol
  mainCtx_to_maxLogOff protocolExtWire_of_loaded)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (
  ProtocolCoreSubCtxs cliProtocolOpsWith)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliPanicLocContracts_of_nonProtocol
  cliStartupPlacement_of_full cli_memcpy_uninit_of_nonProtocol
  cli_memset_uninit_of_nonProtocol nonProtocol_to_runtime nonProtocol_to_wire)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrSend (
  cliSpqrSendExtDeps_of_core cliSpqrSendPanicExtDeps_of_ckNext
  cliSpqrSendPanicExtDeps_of_core cli_ck_message_keys_of_ctx
  cli_ck_next_chain_key_of_ctx cli_mkg_generate_keys_of_ctx
  cli_sha256_compress_of_nonProtocol)
open LibsignalBinary.Proofs.Cli.MainBridge8 (cliExecEval)
open BugInjection.Proofs.Computational.Tier1a.SessionDecode (computeMac_length)
open BugInjection.Proofs.Computational.Tier1a.WrongReceiverNewDecomp (wrongReceiverNewAtom)
open BugInjection.Proofs.Computational.Tier1a.WrongReceiverNew (wrong_receiver_signal_message_new_ok)
open BugInjection.Proofs.Computational.Tier1a.WrongSenderNewDecomp (wrongSenderNewAtom)
open BugInjection.Proofs.Computational.Tier1a.WrongSenderNew (wrong_sender_signal_message_new_ok)
open BugInjection.Proofs.Computational.Tier1a.SignalMsgNewWiring (smNewOfMac_len_le)

/-! ## 1. `OtrMutOps` Model Ops & Pure Length/Domain Helpers -/

/-- Zero-excuse `CliProtocolModelOps` for `OtrMutOps` `send` drivers
(disables unused `set_session_state`, `verify_mac`, and `consume_message_key`
hooks so `Bug18`'s mutated `ChainKey` does not block `CliExtProtocol`). -/
noncomputable def otrMutProtocolOps : CliProtocolModelOps :=
  cliProtocolOpsWith (allowExcuse := False) (allowVerifyMac := False)
    (spqrRecvTerm := fun _ _ => False) (allowSetSessionState := False)
    (allowAllocFormat := True) (allowConsumeMk := False)
    (bobPre := fun _ _ _ _ _ _ _ => False)
    (signalMsgTryFromDom := fun _ => False)
    (allowPksmTryFrom := False) (allowSetUnack := False)

/-- `CliStoresSpqrOps` specialized to an `OtrMutOps realCrypto.F` and pinned to
`aliceOtr0` / `sendCoins0` for `otrPqrValid` & `spqrSendTerminates`. -/
noncomputable def otrMutStoresSpqrOps (ops : OtrMutOps realCrypto.F) :
    CliStoresSpqrOps :=
  { cliStoresSpqrOps with
    otrPqrValid := fun pqr =>
      TopStateTight realCrypto.F realPqxdhPrims.K pqr ∧
      pqr = aliceOtr0.pqrState
    spqrSendTerminates := fun pqr padded =>
      SpqrSendSampleNttTerminates realCrypto.F pqr padded ∧
      pqr = aliceOtr0.pqrState ∧ padded = coinsTapePad sendCoins0.toList
    otrEncryptEval := fun _ K otr pt addrs tape =>
      (otrEncryptPureOf ops K otr pt addrs tape).map fun ((sm, _), otr') =>
        (sm, otr')
    otrSendPre := fun otr pt addrs padded =>
      ∀ (s : Send) pqrKey,
        (spqrV1 realCrypto.F realPqxdhPrims.K).send otr.pqrState padded =
          some (s.state, pqrKey, s.msg) →
        let mks := (ops.ckMessageKeys otr.senderChainKey).generateKeys
          realCrypto.F pqrKey
        let ctext := aesCbcEncrypt aes256Enc mks.cipherKey mks.iv pt
        ops.smDom otr.sessionVersion mks.macKey addrs
          otr.senderRatchetKey.publicKey otr.senderChainKey.index
          otr.previousCounter ctext otr.localIdentityKey
          otr.remoteIdentityKey s.msg }

theorem bug18_smNew_len_le :
    ∀ ver mk addrs srk ctr pctr ct sIk rIk pq,
      pq.length ≤ 100 → (∀ a, addrs = some a → a.length ≤ 64) →
      ((bug18OtrOps realCrypto.F).smNew ver mk addrs srk ctr pctr ct sIk rIk
        pq).1.serialized.length ≤ ct.length + 496 :=
  fun ver mk addrs srk ctr pctr ct sIk rIk pq hpq ha =>
    smNewOfMac_len_le _ (fun s r k m => computeMac_length _ s r k m)
      ver mk addrs srk ctr pctr ct sIk rIk pq hpq ha

theorem wrongReceiver_smNew_len_le :
    ∀ ver mk addrs srk ctr pctr ct sIk rIk pq,
      pq.length ≤ 100 → (∀ a, addrs = some a → a.length ≤ 64) →
      ((wrongReceiverOtrOps realCrypto.F).smNew ver mk addrs srk ctr pctr ct
        sIk rIk pq).1.serialized.length ≤ ct.length + 496 :=
  fun ver mk _addrs srk ctr pctr ct sIk rIk pq hpq _ =>
    smNewOfMac_len_le _ (fun s r k m => computeMac_length _ s r k m)
      ver mk none srk ctr pctr ct sIk rIk pq hpq (fun _ h => by cases h)

theorem wrongSender_smNew_len_le :
    ∀ ver mk addrs srk ctr pctr ct sIk rIk pq,
      pq.length ≤ 100 → (∀ a, addrs = some a → a.length ≤ 64) →
      ((wrongSenderOtrOps realCrypto.F).smNew ver mk addrs srk ctr pctr ct
        sIk rIk pq).1.serialized.length ≤ ct.length + 496 := by
  intro ver mk addrs srk ctr pctr ct sIk rIk pq hpq ha
  refine smNewOfMac_len_le _ (fun s r k m => computeMac_length _ s r k m)
    ver mk (addrs.map (·.drop 18)) srk ctr pctr ct sIk rIk pq hpq ?_
  intro a hmap
  cases addrs with
  | none => cases hmap
  | some orig =>
    simp only [Option.map_some, Option.some.injEq] at hmap; subst hmap
    have := ha orig rfl; simp only [List.length_drop]; omega

theorem ctext_length_ne_zero (ck : BitVec 256) (iv : CryptoGames.CBC.Block)
    (pt : List (BitVec 8)) :
    (aesCbcEncrypt aes256Enc ck iv pt).length ≠ 0 := by
  rw [ctext_length_eq_outLen]; omega

private theorem reaches_pull_pure {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {A B C D : SepProp} {φ : Prop} {Q : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ D) Q) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ D)) Q :=
  Reaches.mono_pre (by sep_perm)
    (Reaches.pure_left fun hp => Reaches.mono_pre (by sep_perm) (h hp))

private theorem mkSpqr0Ext {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (i : Inputs) (Q : Outcome → Prop)
    (sp0 : BitVec 64) (γ : GName) (lseFlag : BitVec 8)
    {ctx : SepProp} [SepPersistent ctx]
    (hnp : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ).Ctx) :
    CliSpqrSendExtDeps (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx
      (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ)
      realCrypto.F realPqxdhPrims.K cliSpqrSendBudgets
      (SignalMessage.new realCrypto.F
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec)
      False (fun g s => g.generateKeys realCrypto.F s) :=
  cliSpqrSendExtDeps_of_core (allowOtr := False)
    (smBuild := SignalMessage.new realCrypto.F
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec)
    (mkgGen := fun g s => g.generateKeys realCrypto.F s)
    hfull hrt i Q sp0 γ lseFlag hnp hlse hlog hm False.elim False.elim
    False.elim False.elim

abbrev SpqrSendOkContract {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) (m : MallocngIface onExit pl) (sfp np : BitVec 64)
    (dqt : Dfrac) (pqr tape : List (BitVec 8)) (pa sa : Nat) : Prop :=
  ∀ sretS : BitVec 64,
    AbiCallOk onExit (pl.atomAddr spqrSendCoinsAtom.id) ctx
      (spqrSendCoinsSpec pl realCrypto.F realPqxdhPrims.K m.Heap m.Block
        sretS sfp np .full dqt pqr tape pa sa
        (spqrSendPhysNeed cliSpqrSendBudgets cliDecodeMaxPhys cliAddEpochMaxPhys)
        (spqrSendSlotsNeed cliSpqrSendBudgets cliDecodeMaxSlots cliAddEpochMaxSlots)
        (spqrSendStackNeed m cliSpqrSendBudgets cliCallocStack cliHookStack))

abbrev SpqrSendPanicContract {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx abortPre : SepProp) (m : MallocngIface onExit pl) (sfp np : BitVec 64)
    (dqt : Dfrac) (pqr tape : List (BitVec 8)) (pa sa : Nat) : Prop :=
  ∀ (rbS : MachineRegs) (sretS : BitVec 64),
    rbS.sp.toNat % 16 = 0 → rbS.x0 = sretS → rbS.x1 = sfp →
    sretS.toNat % 8 = 0 → sretS.toNat + 0x48 ≤ 2 ^ 64 →
    sendPanicsPureB (spqrDeps realCrypto.F realPqxdhPrims.K)
      (spqrHkdfWith realCrypto.F) pqr (coinsTapePad tape) = true →
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id)
      (ctx ∗ regsOwn rbS ∗
        StackBelow rbS.sp
          (spqrSendStackNeed m cliSpqrSendBudgets cliCallocStack cliHookStack) ∗
        ptsToUninit sretS 0x48 ∗ RustVecU8Own m.Block sfp .full pqr ∗
        CoinsState pl dqt np tape ∗ m.Heap pa sa ∗ SpqrOnceStorageInv pl ∗
        abortPre) (fun _ => ⌜False⌝)

abbrev CkNextPanicContract {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx abortPre : SepProp) (m : MallocngIface onExit pl) : Prop :=
  ∀ ckPtr sretPtr dqCk ck pa sa,
    AbiCallOk onExit (pl.symAddr chainKeyNextChainKeySym) ctx
      (chainKeyNextChainKeyPanicSpec m.Heap ckPtr sretPtr dqCk ck abortPre
        pa sa cliSpqrSendBudgets.ckNextChainKeyStack)

abbrev OtrMutExtDepsResult {pl : LinkPlacement} {entryAddr phdrAddr : BitVec 64}
    {phnum : Nat} (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (ctx abortPre : SepProp) [SepPersistent ctx] (ops : OtrMutOps realCrypto.F) :
    Prop :=
  let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
  let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i Q phdrAddr phnum γ
  CliSpqrSendMutExtDeps onExit pl ctx m realCrypto.F realPqxdhPrims.K
    cliSpqrSendBudgets ops ∧ CkNextPanicContract ctx abortPre m

/-! ## 2. Turnkey `OtrMutOps` Live-ELF `send` Driver (`0-sorry`) -/

attribute [local irreducible] Witnesses.aliceInit0Pair

/-- Turnkey zero-excuse live-ELF `send` execution theorem on `aliceSt0` for any
mutant modeled by `OtrMutOps realCrypto.F` (`Bug18`, `WrongReceiverUks`,
`WrongSenderUks`). -/
theorem cli_mutant_send_otrMut_aliceSt0_runsTo {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hplFmt : CliRuntimeFmtPlacement pl)
    (hsyms : CliStoresTraitSymPlacement pl)
    (hlog_al : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes
      tdataBytes)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56)
    (hphnum : elf.phnum = phnum) (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (ops : OtrMutOps realCrypto.F)
    (hsm_addrs : ∀ ver mk addrs srk ctr pctr ct sIk rIk pq,
      (ops.smNew ver mk addrs srk ctr pctr ct sIk rIk pq).2 =
      (ops.smNew ver mk addrs srk ctr pctr ct sIk rIk pq).1.addresses)
    (hsm_len_le : ∀ ver mk addrs srk ctr pctr ct sIk rIk pq,
      pq.length ≤ 100 → (∀ a, addrs = some a → a.length ≤ 64) →
      (ops.smNew ver mk addrs srk ctr pctr ct sIk rIk pq).1.serialized.length ≤
        ct.length + 496)
    (hsmDom_alice : OtrSmDomOf ops realPqxdhPrims.K aliceOtr0 helloBobBytes
      aliceSendAddrs0 sendCoins0.toList)
    (hcarve : ElfCarveSpec elf aliceSendInp LoadedCtx WritableInit)
    (hloaded_np : LoadedCtx ⊢
      CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_dirPut : LoadedCtx ⊢ CliStoresDirPutCtx pl)
    (hloaded_hrm : LoadedCtx ⊢ CliHrmLoadedCtx pl)
    (hloaded_prot : ProtocolCoreSubCtxs pl LoadedCtx)
    (hloaded_ser : LoadedCtx ⊢ ProtocolSessionSerializeCtx pl)
    (hloaded_fmt : LoadedCtx ⊢ CliRuntimeFmtCtx pl)
    (hloaded_derive : LoadedCtx ⊢ ProtocolHandshakeKeysDeriveCtx pl)
    (hloaded_pqxdh : LoadedCtx ⊢ ProtocolPqxdhAcceptCtx pl)
    (hloaded_bob : LoadedCtx ⊢ ProtocolInitBobSessionCtx pl)
    (hloaded_rc : LoadedCtx ⊢ ProtocolRootKeyCreateChainCtx pl)
    (hloaded_find : LoadedCtx ⊢ ProtocolFindRecvChainCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hmut_ext :
      let pops := otrMutProtocolOps
      let sops := otrMutStoresSpqrOps ops
      let hops := sendOnlyHrmOps pops sops (hrmStackMax pops sops)
      let o := cliExecEval (cliRunEval hops) (.send (partyAddress .B))
        aliceSendFs0 sendCoins0.toList helloBobBytes
      ∀ (s0 : State) (_hload : elf.loadState (cliProcessInputs aliceSendInp) = .ok s0)
        (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64)
        (_hnz : featWord ≠ 0#64),
        let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
        let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
        let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
          s0.sp aliceSendInp (· = o) phdrAddr phnum γ
        let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp aliceSendInp phdrAddr
          entryAddr tp phnum lseFlag featWord
        let abortPre := CliAbortPre (CliAbortTidEnv pl (· = o) tp tdataBytes)
        CliSpqrSendMutExtDeps onExit pl mainCtx m realCrypto.F realPqxdhPrims.K
          cliSpqrSendBudgets ops ∧
        (∀ (rb : MachineRegs) (sr sfp ptp lap rap np : BitVec 64)
            (dqp dqt : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8)))
            (pt : List (BitVec 8)) (ao : SepProp)
            (sa_opt : Option (List (BitVec 8))) (tape : List (BitVec 8))
            (pa sa cap : Nat),
          OtrValidAddrs m.Block lap rap sa_opt ao →
          rb.sp.toNat % 16 = 0 → sops.otrStack ≤ cap →
          rb.x0 = sr → rb.x1 = sfp → rb.x2 = ptp →
          rb.x3 = BitVec.ofNat 64 pt.length → rb.x4 = lap → rb.x5 = rap →
          sr.toNat % 8 = 0 → sr.toNat + 120 ≤ 2 ^ 64 →
          sfp.toNat % 8 = 0 → sfp.toNat + 200 ≤ 2 ^ 64 →
          ptp.toNat + pt.length < 2 ^ 64 → pt.length < 2 ^ 30 →
          otr.pqrState.length ≤ 300000 → sops.otrPqrValid otr.pqrState →
          sops.spqrSendTerminates otr.pqrState (coinsTapePad tape) →
          OtrPanicsCond otr tape →
          sops.otrSendPre otr pt sa_opt (coinsTapePad tape) →
          sops.otrPhys pt.length ≤ pa → sops.otrSlots pt.length ≤ sa →
          SpqrSendOkContract mainCtx m sfp np dqt otr.pqrState tape pa sa →
          SpqrSendPanicContract mainCtx abortPre m sfp np dqt otr.pqrState tape pa sa →
          OtrPanicGoal mainCtx abortPre m rb sr sfp ptp np dqp dqt otr pt ao tape
            pa sa cap)) :
    ∃ (smMut : SignalMessage) (outAddrs : Option (List (BitVec 8)))
      (otrMut : OutgoingTripleRatchet (List (BitVec 8)))
      (serBs : List (BitVec 8)),
      otrEncryptPureOf ops realPqxdhPrims.K aliceOtr0 helloBobBytes
        aliceSendAddrs0 (coinsTapePad sendCoins0.toList) =
        .ok ((smMut, outAddrs), otrMut) ∧
      sessEnc [] (some (applyOtrProto otrMut aliceSendSd0)) = some serBs ∧
      cliRun elf aliceSendInp = some (aliceSendOut smMut serBs) := by
  let _ := hloaded_pqxdh; let _ := hloaded_bob
  obtain ⟨⟨smMut, outAddrs⟩, otrMut, heval_otr_raw, hmeta, hall_raw⟩ :=
    aliceOtr0_send_eval_bounds ops.ckMessageKeys ops.ckNextChainKey ops.smNew
      Prod.fst hsm_len_le
  let sops := otrMutStoresSpqrOps ops
  have heval_otr : sops.otrEncryptEval realCrypto.F realPqxdhPrims.K aliceOtr0
      helloBobBytes aliceSendAddrs0 (coinsTapePad sendCoins0.toList) =
      .ok (smMut, otrMut) := by
    have hev : otrEncryptPureOf ops realPqxdhPrims.K aliceOtr0 helloBobBytes
        aliceSendAddrs0 (coinsTapePad sendCoins0.toList) =
        .ok ((smMut, outAddrs), otrMut) := heval_otr_raw
    change (otrEncryptPureOf ops realPqxdhPrims.K _ _ _ _).map _ = _
    rw [hev]; rfl
  have hotr_all : ∀ serAddrs sm otr',
      sops.otrEncryptEval realCrypto.F realPqxdhPrims.K aliceOtr0 helloBobBytes
        serAddrs (coinsTapePad sendCoins0.toList) = .ok (sm, otr') →
      otr'.pqrState.length ≤ 286196 ∧
      ((∀ a, serAddrs = some a → a.length ≤ 64) →
        sm.serialized.length ≤ helloBobBytes.length + 512) := by
    intro serAddrs sm otr' heq
    change (otrEncryptPureOf ops realPqxdhPrims.K _ _ _ _).map _ = _ at heq
    cases h : otrEncryptPureOf ops realPqxdhPrims.K aliceOtr0 helloBobBytes
        serAddrs (coinsTapePad sendCoins0.toList) with
    | error _ => rw [h] at heq; cases heq
    | ok v =>
      rcases v with ⟨⟨sm0, oa0⟩, otr0⟩
      rw [h] at heq; dsimp only [Except.map] at heq; injection heq with hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      exact hall_raw serAddrs (sm0, oa0) otr0 h
  have hplStart := cliStartupPlacement_of_full hfull
  obtain ⟨serBs, hserBs, hrun⟩ := aliceSt0_send_gib2_core
    ⟨hfull, hplFmt, hsyms, htls, hrt, hwire, hwf, hentry, hphdr, hphent, hphnum,
     hbrk, hcarve, hloaded_np, hloaded_dirPut, hloaded_hrm, hloaded_prot,
     hloaded_ser, hloaded_fmt, False.elim, hloaded_derive, hloaded_rc,
     hloaded_find, hwritable⟩
    ⟨sops.otrPqrValid, sops.spqrSendTerminates, sops.otrEncryptEval, sops.otrSendPre,
     smMut, otrMut, fun ht => ⟨ht, rfl⟩, fun ht => ⟨ht, rfl, rfl⟩, heval_otr, hmeta,
     hsmDom_alice, hotr_all⟩
    fun s0 hload γ lseFlag featWord hnz _ hnp_ctx hrt_ctx hm_ctx
        hlse_ctx hcli_ctx hpanic => by
      let pops := otrMutProtocolOps
      let hops := sendOnlyHrmOps pops sops (hrmStackMax pops sops)
      let o := cliExecEval (cliRunEval hops) (.send (partyAddress .B)) aliceSendFs0
        sendCoins0.toList helloBobBytes
      let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      let m := cliMkMallocngGib2 hplStart s0.sp aliceSendInp (· = o) phdrAddr phnum γ
      let abortPre := CliAbortPre (CliAbortTidEnv pl (· = o) tp tdataBytes)
      have hspqr_ctx := cliAllLoadedCtx_to_spqrSend hcli_ctx
      have hspqr_send0 := mkSpqr0Ext hfull hrt aliceSendInp (· = o) s0.sp γ lseFlag
        hnp_ctx hlse_ctx mainCtx_to_maxLogOff hm_ctx
      have hspqr_panic0 := cliSpqrSendPanicExtDeps_of_core (allowOtr := False)
        hfull hrt aliceSendInp (· = o) s0.sp γ lseFlag hnp_ctx hlse_ctx hm_ctx
        hpanic False.elim
      obtain ⟨hextMut, hotr_panic⟩ := hmut_ext s0 hload γ lseFlag featWord hnz
      have hotr_stk := otrEncryptStackNeed_le_max m cliSpqrSendBudgets
        cliCallocStack cliHookStack
      have hsend_ok_fn := fun sretS sfp np dqSt dqt pqr tape pa sa =>
        spqr_send_coins_ok m realCrypto.F realPqxdhPrims.K cliSpqrSendBudgets
          cliDecodeMaxPhys cliDecodeMaxSlots cliAddEpochMaxPhys cliAddEpochMaxSlots
          cliCallocStack cliHookStack abortPre hplStart.cliAll.spqrSend hspqr_ctx
          hrt_ctx hm_ctx hspqr_send0 hspqr_panic0 cli_dec_phys_le cli_dec_slots_le
          cli_add_phys_le cli_add_slots_le hlog_al sretS sfp np dqSt dqt pqr tape
          pa sa
      refine ⟨fun sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa haddr => by
        intro rb cap hsp_al hcap
        dsimp only [AliceSendModel.sops,
          LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.otrEncryptCoinsSpec,
          sops, otrMutStoresSpqrOps]
        refine reaches_pull_pure fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9,
            h10, h11, h12, h13, h14, h15, h16, h17, hsendPre, h19, h20⟩ => ?_
        let e : OtrEntry _ pl _ m realCrypto.F realPqxdhPrims.K cliSpqrSendBudgets ops :=
          ⟨hplStart.cliAll.spqrSend, hspqr_ctx, hextMut, rb, sr, sfp, ptp, lap, rap, np,
           dqp, dqt, otr, pt, ao, sa_opt, tape, pa, sa,
           spqrSendPhysNeed cliSpqrSendBudgets cliDecodeMaxPhys cliAddEpochMaxPhys,
           spqrSendSlotsNeed cliSpqrSendBudgets cliDecodeMaxSlots cliAddEpochMaxSlots,
           spqrSendStackNeed m cliSpqrSendBudgets cliCallocStack cliHookStack, cap,
           haddr, hsp_al, Nat.le_trans hotr_stk hcap, h1, h2, h3, h4, h5, h6, h9, h10,
           h11, h12, h13, h14.1, h16.1, h19, h20⟩
        refine Reaches.mono_post (fun _ => ?_)
          (Reaches.mono_pre (by dsimp only [e, CliHwStorageInv]; sep_perm)
            (otr_encrypt_mutant_ok e hm_ctx hrt_ctx h7 h8 h15 h17 hsendPre
              (fun sretS => hsend_ok_fn sretS sfp np .full dqt otr.pqrState tape pa sa)))
        dsimp only [e, otrPostBody]
        refine sepConj_mono_right _ (AtomSep.sepExists_mono fun _ =>
          sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (AtomSep.sepExists_mono fun _ => AtomSep.sepExists_mono fun _ =>
              AtomSep.sepExists_mono fun _ =>
              sepConj_mono_right _ (sepConj_mono_left _ ?_)))))
        unfold otrEncryptPureOf
        rw [show LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs.coinsTapePad tape =
          coinsTapePad tape from rfl]
        cases (spqrV1 realCrypto.F realPqxdhPrims.K).send otr.pqrState
            (coinsTapePad tape) with
        | none => exact Entails.rfl
        | some v =>
          rcases v with ⟨st', k', msg'⟩; dsimp only [Except.map]
          rw [← hsm_addrs]; exact Entails.rfl,
        fun rb sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa cap
            haddr hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 hsr1 hsr2 hsf1 hsf2 hpt1 hpt2
            hpqr_len hval hterm hpan hsendPre hpa hsa =>
          hotr_panic rb sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa
            sa cap haddr hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 hsr1 hsr2 hsf1 hsf2
            hpt1 hpt2 hpqr_len hval hterm hpan hsendPre hpa hsa
            (fun sretS => hsend_ok_fn sretS sfp np .full dqt otr.pqrState tape pa sa)
            (fun rbS sretS hspS hx0S hx1S hsret_al hsret_bnd hpanP =>
              spqr_send_coins_panic m realCrypto.F realPqxdhPrims.K
                mlkem768Incremental_encaps1Total
                cliSpqrSendBudgets cliDecodeMaxPhys cliDecodeMaxSlots
                cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliHookStack
                abortPre hplStart.cliAll.spqrSend hspqr_ctx hrt_ctx hm_ctx
                hspqr_send0 hspqr_panic0 cli_dec_phys_le cli_dec_slots_le
                cli_add_phys_le cli_add_slots_le rbS sretS sfp np .full dqt
                otr.pqrState tape pa sa _ hspS (Nat.le_refl _) hx0S hx1S hsret_al
                hsret_bnd hsf1 (by omega) hpqr_len hval.1 hterm.1 hpanP
                (Nat.le_trans (by
                  dsimp only [AliceSendModel.sops, sops, otrMutStoresSpqrOps,
                    cliStoresSpqrOps, concreteStoresSpqrOps, otrEncryptPhysNeed]; omega) hpa)
                (Nat.le_trans (by
                  dsimp only [AliceSendModel.sops, sops, otrMutStoresSpqrOps,
                    cliStoresSpqrOps, concreteStoresSpqrOps, otrEncryptSlotsNeed]; omega) hsa))⟩
  exact ⟨smMut, outAddrs, otrMut, serBs, heval_otr_raw, hserBs, hrun⟩

/-! ## 3. Turnkey Panic Adapters & Mutant `OtrMutExtDeps` Builders -/

/-- Generic panic-branch adapter directly forwarding `sops.otrSendPre`
(`WrongSenderUks`, `WrongReceiverUks`, `Bug18`). -/
theorem otrMut_panic_of_sendPre {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx abortPre : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {ops : OtrMutOps realCrypto.F}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hext : CliSpqrSendMutExtDeps onExit pl ctx m realCrypto.F realPqxdhPrims.K
      cliSpqrSendBudgets ops)
    (hck_panic : CkNextPanicContract ctx abortPre m)
    (rb : MachineRegs) (sr sfp ptp lap rap np : BitVec 64)
    (dqp dqt : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (pt : List (BitVec 8)) (ao : SepProp)
    (sa_opt : Option (List (BitVec 8))) (tape : List (BitVec 8))
    (pa sa cap : Nat)
    (haddr : OtrValidAddrs m.Block lap rap sa_opt ao)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : (otrMutStoresSpqrOps ops).otrStack ≤ cap)
    (hx0 : rb.x0 = sr) (hx1 : rb.x1 = sfp) (hx2 : rb.x2 = ptp)
    (hx3 : rb.x3 = BitVec.ofNat 64 pt.length) (hx4 : rb.x4 = lap)
    (hx5 : rb.x5 = rap) (hsf1 : sfp.toNat % 8 = 0)
    (hsf2 : sfp.toNat + 200 ≤ 2 ^ 64) (hpt1 : ptp.toNat + pt.length < 2 ^ 64)
    (hpt2 : pt.length < 2 ^ 30) (hpqr_len : otr.pqrState.length ≤ 300000)
    (hval : (otrMutStoresSpqrOps ops).otrPqrValid otr.pqrState)
    (hterm : (otrMutStoresSpqrOps ops).spqrSendTerminates otr.pqrState
      (coinsTapePad tape))
    (hpan : OtrPanicsCond otr tape)
    (hsendPre : (otrMutStoresSpqrOps ops).otrSendPre otr pt sa_opt
      (coinsTapePad tape))
    (hpa : (otrMutStoresSpqrOps ops).otrPhys pt.length ≤ pa)
    (hsa : (otrMutStoresSpqrOps ops).otrSlots pt.length ≤ sa)
    (hsend_ok : SpqrSendOkContract ctx m sfp np dqt otr.pqrState tape pa sa)
    (hsend_panic : SpqrSendPanicContract ctx abortPre m sfp np dqt otr.pqrState
      tape pa sa) :
    OtrPanicGoal ctx abortPre m rb sr sfp ptp np dqp dqt otr pt ao tape
      pa sa cap :=
  Reaches.mono_pre (by dsimp only [CliHwStorageInv]; sep_perm)
    (otr_encrypt_mutant_panic
      ⟨hpl, hctx, hext, rb, sr, sfp, ptp, lap, rap, np, dqp, dqt, otr, pt, ao,
       sa_opt, tape, pa, sa,
       spqrSendPhysNeed cliSpqrSendBudgets cliDecodeMaxPhys cliAddEpochMaxPhys,
       spqrSendSlotsNeed cliSpqrSendBudgets cliDecodeMaxSlots cliAddEpochMaxSlots,
       spqrSendStackNeed m cliSpqrSendBudgets cliCallocStack cliHookStack, cap,
       haddr, hsp,
       Nat.le_trans (otrEncryptStackNeed_le_max m cliSpqrSendBudgets cliCallocStack
         cliHookStack) hcap,
       hx0, hx1, hx2, hx3, hx4, hx5, hsf1, hsf2, hpt1, hpt2, hpqr_len, hval.1,
       hterm.1, hpa, hsa⟩
      hck_panic hsendPre hpan hsend_ok hsend_panic)

/-- Generic panic-branch adapter from `CliSpqrSendMutExtDeps` + `hck_panic` when
`ops.smDom` holds whenever `ct.length ≠ 0 ∧ pq.length ≠ 0` (covers `Bug18` and
`WrongReceiverUks`). -/
theorem otrMut_panic_of_nzDom {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx abortPre : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {ops : OtrMutOps realCrypto.F}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hext : CliSpqrSendMutExtDeps onExit pl ctx m realCrypto.F realPqxdhPrims.K
      cliSpqrSendBudgets ops)
    (hck_panic : CkNextPanicContract ctx abortPre m)
    (hdom_nz : ∀ ver mk addrs srk ctr pctr ct lik rik pq,
      ct.length ≠ 0 → pq.length ≠ 0 →
      ops.smDom ver mk addrs srk ctr pctr ct lik rik pq)
    (rb : MachineRegs) (sr sfp ptp lap rap np : BitVec 64)
    (dqp dqt : Dfrac) (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (pt : List (BitVec 8)) (ao : SepProp)
    (sa_opt : Option (List (BitVec 8))) (tape : List (BitVec 8))
    (pa sa cap : Nat)
    (haddr : OtrValidAddrs m.Block lap rap sa_opt ao)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : (otrMutStoresSpqrOps ops).otrStack ≤ cap)
    (hx0 : rb.x0 = sr) (hx1 : rb.x1 = sfp) (hx2 : rb.x2 = ptp)
    (hx3 : rb.x3 = BitVec.ofNat 64 pt.length) (hx4 : rb.x4 = lap)
    (hx5 : rb.x5 = rap) (hsf1 : sfp.toNat % 8 = 0)
    (hsf2 : sfp.toNat + 200 ≤ 2 ^ 64) (hpt1 : ptp.toNat + pt.length < 2 ^ 64)
    (hpt2 : pt.length < 2 ^ 30) (hpqr_len : otr.pqrState.length ≤ 300000)
    (hval : (otrMutStoresSpqrOps ops).otrPqrValid otr.pqrState)
    (hterm : (otrMutStoresSpqrOps ops).spqrSendTerminates otr.pqrState
      (coinsTapePad tape))
    (hpan : OtrPanicsCond otr tape)
    (hpa : (otrMutStoresSpqrOps ops).otrPhys pt.length ≤ pa)
    (hsa : (otrMutStoresSpqrOps ops).otrSlots pt.length ≤ sa)
    (hsend_ok : SpqrSendOkContract ctx m sfp np dqt otr.pqrState tape pa sa)
    (hsend_panic : SpqrSendPanicContract ctx abortPre m sfp np dqt otr.pqrState
      tape pa sa) :
    OtrPanicGoal ctx abortPre m rb sr sfp ptp np dqp dqt otr pt ao tape
      pa sa cap :=
  otrMut_panic_of_sendPre hpl hctx hext hck_panic rb sr sfp ptp lap rap np
    dqp dqt otr pt ao sa_opt tape pa sa cap haddr hsp hcap hx0 hx1 hx2 hx3 hx4
    hx5 hsf1 hsf2 hpt1 hpt2 hpqr_len hval hterm hpan
    (fun s pqrKey hsp_ => by
      have hmsg_nz : s.msg.length ≠ 0 := by
        rw [hterm.2.1, hterm.2.2] at hsp_; exact aliceOtr0_spqr_msg_ne_nil hsp_
      exact hdom_nz _ _ _ _ _ _ _ _ _ _ (ctext_length_ne_zero _ _ pt) hmsg_nz)
    hpa hsa hsend_ok hsend_panic

private theorem smNewStackNeed_gib2_le {pl : LinkPlacement}
    {entryAddr phdrAddr : BitVec 64} {phnum : Nat}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName) :
    smNewStackNeed (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ) ≤ cliSpqrSendBudgets.signalMsgNewStack := by
  have hms : (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
    sp0 i Q phdrAddr phnum γ).mallocStackNeed = 4880 := rfl
  have hfs : (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
    sp0 i Q phdrAddr phnum γ).freeStackNeed = 1680 := rfl
  dsimp only [smNewStackNeed, cliSpqrSendBudgets]; rw [hms, hfs]; decide

private theorem mkSmNewMutExtDeps {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) {ctx abortPre : SepProp} [SepPersistent ctx]
    (ops : OtrMutOps realCrypto.F)
    (hck_mk_eq : ops.ckMessageKeys = fun ck => ck.messageKeys realCrypto.F)
    (hck_nx_eq : ops.ckNextChainKey = fun ck =>
      ⟨bytesToKey32 (chainHmac realCrypto.F ck.key chainKeySeed), ck.index + 1⟩)
    (hnp : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl ctx)
    (hck_mk : ctx ⊢ ProtocolChainKeyMsgKeysCtx pl)
    (hmkg : ctx ⊢ ProtocolMkgGenCtx pl)
    (hck_nx : ctx ⊢ ProtocolChainKeyNextCtx pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics")
      .discarded lseFlag)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ).Ctx)
    (hpanic : CliPanicLocContracts
      (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx
      (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
        sp0 i Q phdrAddr phnum γ).Heap abortPre)
    (hsm_ok :
      let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
      let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
        sp0 i Q phdrAddr phnum γ
      ∀ macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
          remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver
          macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg
          localIk remoteIk pa sa,
        OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn →
        ops.smDom ver macKey serializedAddrs srk counter prevCounter ct localIk
          remoteIk pqMsg →
        AbiCallOk onExit (pl.symAddr signalMessageNewSym) ctx
          (signalMessageNewCallSpecOf ops.smNew m.Heap m.Block macKeyPtr
            localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
            pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey
            addrOwn serializedAddrs srk counter prevCounter ct pqMsg localIk
            remoteIk pa sa
            (cliSpqrSendBudgets.signalMsgNewPhys ct.length pqMsg.length)
            (cliSpqrSendBudgets.signalMsgNewSlots ct.length pqMsg.length)
            cliSpqrSendBudgets.signalMsgNewStack)) :
    OtrMutExtDepsResult (phdrAddr := phdrAddr) (phnum := phnum)
      hfull i Q sp0 γ ctx abortPre ops := by
  unfold OtrMutExtDepsResult; intro onExit m
  have hspqr0 := mkSpqr0Ext hfull hrt i Q sp0 γ lseFlag hnp hlse hlog hm
  have hckp := (cliSpqrSendPanicExtDeps_of_ckNext (allowOtr := True) hfull hrt
    i Q sp0 γ lseFlag hnp (fun _ => hprot.crypto) (fun _ => hck_nx) hlse hm
    hpanic).ck_next_chain_key_panic trivial
  exact ⟨⟨hrt,
    by rw [hck_mk_eq]
       exact cli_ck_message_keys_of_ctx hfull i Q sp0 γ hnp hprot.crypto hck_mk hm,
    cli_mkg_generate_keys_of_ctx hfull i Q sp0 γ hnp hprot.crypto hmkg hm,
    by rw [hck_nx_eq]
       exact cli_ck_next_chain_key_of_ctx hfull i Q sp0 γ hnp hprot.crypto hck_nx hm,
    hsm_ok, hspqr0.aes256_cbc_encrypt_ok, hspqr0.fmt_inner_err_ok⟩, hckp⟩

/-- Builds `CliSpqrSendMutExtDeps` + `ChainKey::next_chain_key` panic contract
for `Natural/Bug18`. -/
theorem cli_bug18_mut_ext_deps {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) {ctx abortPre : SepProp} [SepPersistent ctx]
    (hnp : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl ctx)
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hmkg : ctx ⊢ ProtocolMkgGenCtx pl)
    (hcode_mk : ctx ⊢ CodeAtomLoaded bug18MsgKeysAtom pl)
    (hcode_nx : ctx ⊢ CodeAtomLoaded bug18NextCkAtom pl)
    (hloc321 : ctx ⊢ PanicConstLocationCtx
      (bytesOfString "attempt to add with overflow")
      (pl.atomAddr
        LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom.id))
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics")
      .discarded lseFlag)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ).Ctx)
    (hpanic : CliPanicLocContracts
      (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx
      (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
        sp0 i Q phdrAddr phnum γ).Heap abortPre)
    (hsym_mk : pl.symAddr chainKeyMessageKeysSym =
      pl.atomAddr bug18MsgKeysAtom.id)
    (hsym_nx : pl.symAddr chainKeyNextChainKeySym =
      pl.atomAddr bug18NextCkAtom.id)
    (hnoVen_mk : ∀ off, pl.veneerAt bug18MsgKeysAtom.id off = none)
    (hnoVen_nx : ∀ off, pl.veneerAt bug18NextCkAtom.id off = none) :
    OtrMutExtDepsResult (phdrAddr := phdrAddr) (phnum := phnum)
      hfull i Q sp0 γ ctx abortPre (bug18OtrOps realCrypto.F) := by
  unfold OtrMutExtDepsResult; intro onExit m
  have hrt_ctx := nonProtocol_to_runtime hnp
  have hw_ctx := nonProtocol_to_wire hnp
  have hms : m.mallocStackNeed = 4880 := rfl
  have hrs : m.reallocStackNeed = 4960 := rfl
  have hspqr0 := mkSpqr0Ext hfull hrt i Q sp0 γ lseFlag hnp hlse hlog hm
  have hsha := cli_sha256_compress_of_nonProtocol hfull i Q sp0 γ hnp hm
  have hmc := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  have hms_ := cli_memset_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  have hhmac := fun pa sa dst kptr dptr dqK dqD k d =>
    hmac_sha256_atom_ok realCrypto.F (m.Heap pa sa) dst kptr dptr dqK dqD k d
      hprot.crypto hfull.protocolFull.core.no_veneers (hsha pa sa) hmc hms_
  have hwire_ext := protocolExtWire_of_loaded hrt hrt_ctx hwire hw_ctx m hm
    (by rw [hrs]; decide)
  have hprost := protocolProstPrimitives_ok m hfull.protocolFull.core
    hprot.codecsCore hprot.allocDrop hrt_ctx hm hwire_ext
    (cliExtMal_gib2_of_nonProtocol (cliStartupPlacement_of_full hfull) hrt hwire
      hnp hprot.core hm).2.2.2
  refine ⟨⟨hrt, fun ckPtr sretPtr dqCk ck pa sa => by
      rw [hsym_mk]
      exact abiCallOk_conseq
        (bug18_message_keys_atom_ok realCrypto.F m ckPtr sretPtr dqCk ck pa sa
          cliSpqrSendBudgets.ckMessageKeysStack
          (by dsimp only [cliSpqrSendBudgets]; rw [hms]; decide) hcode_mk hnoVen_mk
          (hrt.rust_alloc_ok m pa sa hrt_ctx hm)
          (hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx)
          (fun dst kptr => hhmac pa sa dst kptr ckPtr .full dqCk _ _))
        (Nat.le_refl _)
        (fun _ => by dsimp only [bug18MsgKeysCallSpec, chainKeyMessageKeysCallSpecOf]; sep_perm)
        (fun _ _ => by dsimp only [bug18MsgKeysCallSpec, chainKeyMessageKeysCallSpecOf, bug18OtrOps]; exact Entails.rfl),
    cli_mkg_generate_keys_of_ctx hfull i Q sp0 γ hnp hprot.crypto hmkg hm,
    fun ckPtr sretPtr dqCk ck pa sa => by
      rw [hsym_nx]
      exact abiCallOk_conseq
        (bug18_next_chain_key_atom_ok realCrypto.F m.Heap ckPtr sretPtr dqCk ck pa sa
          cliSpqrSendBudgets.ckNextChainKeyStack
          (by dsimp only [cliSpqrSendBudgets]; decide) hcode_nx hnoVen_nx
          (fun dst kptr => hhmac pa sa dst kptr ckPtr .full dqCk _ _))
        (Nat.le_refl _)
        (fun _ => by dsimp only [bug18NextCkCallSpec, chainKeyNextChainKeyCallSpecOf]; sep_perm)
        (fun _ _ => by dsimp only [bug18NextCkCallSpec, chainKeyNextChainKeyCallSpecOf, bug18OtrOps]; sep_perm),
    fun macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
        remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver
        macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg
        localIk remoteIk pa sa haddr _ =>
      abiCallOk_conseq
        (signal_message_new_valid_sym_ok realCrypto.F m hwire_ext hprost
          macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr
          remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver
          macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg
          localIk remoteIk pa sa haddr hfull.protocolFull.core hrt hprot.core
          hprot.crypto hcodecs hrt_ctx hm hsha hmc hms_)
        (smNewStackNeed_gib2_le hfull i Q sp0 γ)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl),
    hspqr0.aes256_cbc_encrypt_ok, hspqr0.fmt_inner_err_ok⟩,
    fun ckPtr sretPtr dqCk ck pa sa => by
      rw [hsym_nx]
      exact bug18_next_chain_key_panic_loc_ok realCrypto.F ckPtr sretPtr dqCk ck
        abortPre pa sa cliSpqrSendBudgets.ckNextChainKeyStack
        (by dsimp only [PANIC_HOOK_STACK, cliSpqrSendBudgets]; decide)
        hcode_nx hnoVen_nx hloc321
        (fun dst kptr => hhmac pa sa dst kptr ckPtr .full dqCk _ _) hpanic⟩

private theorem mkSmNewCalleeHelpers {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    {ctx : SepProp} [SepPersistent ctx]
    (hnp : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl ctx)
    (hcode_mac : ctx ⊢ CodeAtomLoaded computeMacAtom pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ).Ctx) :
    let onExit := fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ
    (∀ pa' sa', AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa' sa' m.mallocStackNeed)) ∧
    (∀ ptr sz pa' sa', AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr sz pa' sa' m.freeStackNeed)) ∧
    AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx
      rustNoAllocShimSpec ∧
    (∀ pkPtr dq pk pa' sa', AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
      (publicKeySerializeSpec m pkPtr dq pk pa' sa')) ∧
    (∀ dq bs, AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpyUninitSpec dq bs)) ∧
    (∀ val vecPtr bufPtr cap bs, AbiCallOk onExit
      (pl.atomAddr prostEncodeVarintVecAtom.id) ctx
      (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs)) ∧
    (∀ sr sIk rIk mkPtr msgPtr dqS dqR dqK dqM sIkV rIkV mkV msgV pa' sa',
      AbiCallOk onExit (pl.atomAddr computeMacAtom.id) ctx
        (computeMacSpec realCrypto.F m sr sIk rIk mkPtr msgPtr
          dqS dqR dqK dqM sIkV rIkV mkV msgV pa' sa')) ∧
    (∀ ptr dq hdr, AbiCallOk onExit
      (pl.atomAddr encLenWireSignalMessageAtom.id) ctx
      (wireSignalMessageEncodedLenSpec ptr dq hdr)) := by
  intro onExit m
  have hrt_ctx := nonProtocol_to_runtime hnp
  have hsha := cli_sha256_compress_of_nonProtocol hfull i Q sp0 γ hnp hm
  have hmc := cli_memcpy_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  have hms_ := cli_memset_uninit_of_nonProtocol (onExit := onExit) hfull hnp
  exact
    ⟨fun pa' sa' => hrt.rust_alloc_ok m pa' sa' hrt_ctx hm,
     fun ptr sz pa' sa' =>
       dealloc_no_refund_in_runtime_ctx m ptr sz pa' sa' hfull.protocolFull.core
         hrt_ctx hm,
     hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx,
     fun pkPtr dq pk pa' sa' =>
       public_key_serialize_sym_ok m pkPtr dq pk pa' sa' hfull.protocolFull.core
         hrt hprot.core hrt_ctx hm,
     hmc,
     fun val vecPtr bufPtr cap bs =>
       prost_encode_varint_cap_code_ok val vecPtr bufPtr cap bs
         (hprot.codecsCore.trans
           (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)),
     fun sr sIk rIk mkPtr msgPtr dqS dqR dqK dqM sIkV rIkV mkV msgV pa' sa' =>
       compute_mac_atom_of_code_ok realCrypto.F m sr sIk rIk mkPtr msgPtr dqS
         dqR dqK dqM sIkV rIkV mkV msgV pa' sa' hfull.protocolFull.core hrt
         hprot.core hprot.crypto hcode_mac hrt_ctx hm hsha hmc hms_,
     fun ptr dq hdr =>
       wire_signal_message_encoded_len_ctx_ok ptr dq hdr hprot.codecsCore⟩

/-- Builds `CliSpqrSendMutExtDeps` + `ChainKey::next_chain_key` panic contract
for `Historical/WrongReceiverUks`. -/
theorem cli_wrongReceiver_mut_ext_deps {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) {ctx abortPre : SepProp} [SepPersistent ctx]
    (hnp : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl ctx)
    (hck_mk : ctx ⊢ ProtocolChainKeyMsgKeysCtx pl)
    (hmkg : ctx ⊢ ProtocolMkgGenCtx pl)
    (hck_nx : ctx ⊢ ProtocolChainKeyNextCtx pl)
    (hcode_new : ctx ⊢ CodeAtomLoaded wrongReceiverNewAtom pl)
    (hcode_mac : ctx ⊢ CodeAtomLoaded computeMacAtom pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics")
      .discarded lseFlag)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ).Ctx)
    (hpanic : CliPanicLocContracts
      (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx
      (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
        sp0 i Q phdrAddr phnum γ).Heap abortPre)
    (hsym_new : pl.symAddr signalMessageNewSym =
      pl.atomAddr wrongReceiverNewAtom.id)
    (hnoVen_new : ∀ off, pl.veneerAt wrongReceiverNewAtom.id off = none) :
    OtrMutExtDepsResult (phdrAddr := phdrAddr) (phnum := phnum)
      hfull i Q sp0 γ ctx abortPre (wrongReceiverOtrOps realCrypto.F) := by
  unfold OtrMutExtDepsResult; intro onExit m
  obtain ⟨halloc, hdealloc, hnoa, hpkser, hmc, hvar, hmac, henc⟩ :=
    mkSmNewCalleeHelpers hfull hrt i Q sp0 γ hnp hprot hcode_mac hm
  refine mkSmNewMutExtDeps hfull hrt i Q sp0 γ lseFlag
    (wrongReceiverOtrOps realCrypto.F) rfl rfl hnp hprot hck_mk hmkg hck_nx
    hlse hlog hm hpanic fun macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
      ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik
      dqPq ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg
      localIk remoteIk pa sa _ hdom => by
    rw [hsym_new]
    exact abiCallOk_conseq
      (wrong_receiver_signal_message_new_ok realCrypto.F m macKeyPtr
        localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
        pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq ver macKey addrOwn
        serializedAddrs srk counter prevCounter ct pqMsg localIk remoteIk pa sa
        hdom.1 hdom.2 hcode_new hnoVen_new halloc hdealloc hnoa hpkser hmc hvar
        hmac henc)
      (smNewStackNeed_gib2_le hfull i Q sp0 γ)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)

/-- Builds `CliSpqrSendMutExtDeps` + `ChainKey::next_chain_key` panic contract
for `Historical/WrongSenderUks`. -/
theorem cli_wrongSender_mut_ext_deps {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hrt : RuntimeSatisfiesModule pl) (hwire : WireSatisfiesModule pl)
    (i : Inputs) (Q : Outcome → Prop) (sp0 : BitVec 64) (γ : GName)
    (lseFlag : BitVec 8) {ctx abortPre : SepProp} [SepPersistent ctx]
    (hnp : ctx ⊢ CliNonProtocolLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hprot : ProtocolCoreSubCtxs pl ctx)
    (hck_mk : ctx ⊢ ProtocolChainKeyMsgKeysCtx pl)
    (hmkg : ctx ⊢ ProtocolMkgGenCtx pl)
    (hck_nx : ctx ⊢ ProtocolChainKeyNextCtx pl)
    (hcode_new : ctx ⊢ CodeAtomLoaded wrongSenderNewAtom pl)
    (hcode_mac : ctx ⊢ CodeAtomLoaded computeMacAtom pl)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics")
      .discarded lseFlag)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hm : ctx ⊢ (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
      sp0 i Q phdrAddr phnum γ).Ctx)
    (hpanic : CliPanicLocContracts
      (fun out => ∃ o, Q o ∧ OutcomeMatchesProcess o out) pl ctx
      (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull)
        sp0 i Q phdrAddr phnum γ).Heap abortPre)
    (hsym_new : pl.symAddr signalMessageNewSym =
      pl.atomAddr wrongSenderNewAtom.id)
    (hnoVen_new : ∀ off, pl.veneerAt wrongSenderNewAtom.id off = none) :
    OtrMutExtDepsResult (phdrAddr := phdrAddr) (phnum := phnum)
      hfull i Q sp0 γ ctx abortPre (wrongSenderOtrOps realCrypto.F) := by
  unfold OtrMutExtDepsResult; intro onExit m
  have hrs : m.reallocStackNeed = 4960 := rfl
  have hwire_ext := protocolExtWire_of_loaded hrt (nonProtocol_to_runtime hnp) hwire
    (nonProtocol_to_wire hnp) m hm (by rw [hrs]; decide)
  obtain ⟨halloc, hdealloc, hnoa, hpkser, hmc, hvar, hmac, henc⟩ :=
    mkSmNewCalleeHelpers hfull hrt i Q sp0 γ hnp hprot hcode_mac hm
  refine mkSmNewMutExtDeps hfull hrt i Q sp0 γ lseFlag
    (wrongSenderOtrOps realCrypto.F) rfl rfl hnp hprot hck_mk hmkg hck_nx
    hlse hlog hm hpanic fun macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr
      ctPtr localIkPtr remoteIkPtr pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik
      dqPq ver macKey addrOwn serializedAddrs srk counter prevCounter ct pqMsg
      localIk remoteIk pa sa haddr hdom => by
    rw [hsym_new]
    rcases haddr with ⟨_, hnone, _⟩ | ⟨hlocalNz, dqL, dqR, lName, rName,
        lDev, rDev, hserEq, haddrEq⟩
    · rw [hnone] at hdom; cases hdom.2.2
    · subst haddrEq
      exact abiCallOk_conseq
        (wrong_sender_signal_message_new_ok realCrypto.F m macKeyPtr
          localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr
          pqMsgPtr sretPtr dqMac dqSrk dqCt dqLik dqRik dqPq dqL dqR lName rName
          lDev rDev ver macKey serializedAddrs srk counter prevCounter ct pqMsg
          localIk remoteIk pa sa hlocalNz hserEq hdom.2.2 hdom.1 hdom.2.1
          hcode_new hnoVen_new halloc hdealloc hnoa hpkser
          (fun sr strP dqStr str =>
            service_id_parse_sym_ok sr strP dqStr str hfull.protocolFull.core
              hwire_ext hprot.core)
          hmc hvar hmac henc)
        (smNewStackNeed_gib2_le hfull i Q sp0 γ)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)

end BugInjection.Proofs.Computational.Tier1a.OtrMutSendDriver
