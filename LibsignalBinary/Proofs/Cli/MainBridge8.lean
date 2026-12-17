/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.MainBridge5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AddressParamDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.E2E.V1.SpqrV1FactsPure
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.CBCDec
import LibsignalBinary.Proofs.SpqrV1.InitFacts
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.Protocol.BundlePure
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.Run
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ParseDefs

/-! # CLI Core HRM/Pre-Key Bridges, `.gib2` Budgets, `FsReadEquiv` Transfer, & `cliExecEval` Bridges (`Cli.MainBridge8`)
Unified address-parametric bridges for `try_decrypt_with_state`, ratchet, handshake initiate,
pre-key decrypt, `concreteHrmModelOps`/`defaultHrmModelOps`, `.gib2` budget bounds, `FsReadEquiv`
transfer, and clause-by-clause `cliExecEval` bridges in [LibsignalBinary](../../../README.md). -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainBridge8

open Arm64
open Arm64.Process (ProcessInputs bytesOfString initFsState)
open AtomSep (cStringOfBytes)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames (Party)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.AES256 (aes256Dec aes256Enc)
open CryptoGames.CBC (AesKey Block blockToBytesLE bytesToBlock bytesToBlock_blockToBytesLE nBlocks)
open CryptoGames.HMAC (hmacSha256Trunc8 hmacWith keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.Ratchet (chainHmac chainKeySeed clampScalar createChain)
open CryptoGames.LibsignalSession (
  ChainKey Crypto GhostState IdentityKey KeyPair MessageKeyGenerator MessageType Mut
  OutgoingTripleRatchet Params PublicKey RatchetState SessionState ShaCompress SignalMessage
  SignalMessageProtoCodec SignalProtocolError Spqr TripleRatchet
  aesCbcDecrypt aesCbcEncrypt computeMac currentVersion initializeInitiatorSession
  initializeRecipientSession liftE macIds rootCreateChain serializeContent zoom
)
open CryptoGames.LibsignalSessionApi (KyberPayload PendingKyberPreKey PreKeySignalMessage ProtoPreKeySignalMessage)
open CryptoGames.LibsignalSessionApi.Prost (bytesField uint32Field)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalProtoCodec (encode encodeBytesField encodeKey encodeUint32Field encodeVarint protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (addrBytes serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (
  Direction libsignalChainParams libsignalSpqrParams recv recvKeyToSalt? recvPanicsB recv_key_valid
  sendPanicsB sendPanicsPureB spqrDeps spqrHkdfWith spqrV1 spqrV1Init spqrV1Init_eq toSpqrModel
)
open CryptoVerification.E2E (
  LocalIdentity PEParams PreKeyBundleFields PreKeyMessageFields RecordExtras ResponderPreKeySecrets
  UnreachedPqxdhPrimitives acceptInput djbKey encodeRecordUnderExtras firstMessageBody fitVec
  initiateInput initiateKemCoins initiateState initiateTapeLen initiatorRecordExtras keyPairOf
  kyberKey modelPrims ofU8 pqxdhSpqrSession responderRecordExtras toU8 u32 u8Vec vecU8 wirePrekey wireWhisper
)
open CryptoVerification.E2E.V1 (spqrV1Send_msg_len_le)
open CryptoVerification.SignalSession (
  Address ArgvFitsInitialStack Cmd DirReadEquiv FsReadEquiv Inputs InputsFsValid LoadablePath
  Outcome OutcomeDirReadEquiv PqKyberKey PqParty PrintableAsciiArg PublicBundle baseKeysFile
  bundleDir cliProcessInputs coinsFile dirsFold filesFold filesOf fsView fsView_initFsState
  isBaseKeysPath isPublicPath maxPlaintextBytes observe pqInputs pqxdhExpectedOutcome preKeysNamedBy
  publicBundleOf realCrypto realPEParams realPqxdhPrims stdinCapBytes
)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (decodeProto pksmParse)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges (x25519Ref_clampScalar)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTight topStateTight_init topStateTight_length_le topStateTight_send
)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (LoadableFile normalizePath_head_slash splitSlash_go_append_slash)
open LibsignalBinary.Proofs.Protocol.BundlePure (privateKeyClamped_keyPairGenerate privateKeyClamped_keyPairOf)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (SenderChainClamped)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_CALL_PHYS IO_CALL_SLOTS IO_STEP_PHYS IO_STEP_SLOTS STDIN_CAP)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DIR_GET_PHYS DIR_GET_SLOTS DirValidRead dirEffectivePath dirGetOpt dirLookup
  idKeyPairFileBytes identitiesDirBytes lastResortKyberDirBytes oneTimeKyberDirBytes
  oneTimePreKeysDirBytes regIdFileBytes sessionsDirBytes signedPreKeysDirBytes
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor ValidAddressPair ValidCliAddress addrOfParty
  argv_valid_of_validCliAddress isAciUuid_length pqInitInputsFRawFor pqInitModelFor pqInputsFor
  pqRecvInputsFor pqRecvWhisperModelFor pqSendInputsFor pqSendModelFor pqxdhExpectedOutcomeFor
  pqxdhSessionDecryptModelFor pqxdhSessionParamsFor recvPrekeyStateFor
)
open LibsignalBinary.Proofs.Cli.Coins (coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ParseDefs (pathBytes splitId splitSigned)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CiphertextMessageVal CliCallVal PreKeyBundleData StoresState addressTextBytes kemPublicKeyDecode parseCliAddress
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (curveKeyPairDecode decodeIdentityKey serializeProtocolAddresses)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (PksmNewBounded isSameAccountBool kemKeyPairOpt optKyberLen)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyOtrChain applyOtrProto applyTrProto evalMkgGenerateKeys spqrInitialStateRes)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  dirUpsert evalGetIdentityKeyPair evalGetKyberPreKey evalGetLocalRegId evalGetPreKey
  evalGetSignedPreKey evalLoadSession evalMarkKyberUsed evalPeerIdentity
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps coinsTapePad otrEncryptPure)
open LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure (otrEncryptPure_eq_model)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  ratchetDecSignalDom ratchetDecSignalEval ratchetEncDom ratchetEncEval ratchetEncFinish
  ratchetIsSelfSend ratchetPhys ratchetSlots
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt (ratchetEncFullDom)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (TryDecryptWithStateBounded evalIsSelfSend evalTryDecryptWithState)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  handshakeInitDom handshakeInitEval handshakeInitPhys handshakeInitSlots
  initBuildSecrets initBuildSessionState initKemCoins initKeyPairFromRaw32 initSpqrParams
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SessionTargetReady handshakeDecPrekeyDom handshakeDecPrekeyEval
  handshakeDecPrekeyPhys handshakeDecPrekeySlots handshakeProcessPrekeyEval
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  COMMIT_PHYS COMMIT_SLOTS CommitDirValid CommitEntryValid CommitStoresValid
  coinsPathBytes commitDirChanges commitStoresEntries mainValidPhys mainValidSlots
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  BundleAllValidRead BundleFileValidRead CLI_RUN_FIXED_PHYS CLI_RUN_FIXED_SLOTS addressFileBytes
  bundleReadFileOpt cliRunDom cliRunEval cliRunInitPhys cliRunInitSlots cliRunMsgSlots cliRunPhys
  cliRunRecvPhys cliRunSendPhys cliRunSlots cmSerializedLen encodeSendWire idKeyFileBytes
  kpkFileBytes opkFileBytes readBundleData? resolveOwnAddress? spkFileBytes
)
open LibsignalBinary.Proofs.Cli.Spec (BundleFilesFlatRaw BundleReadWithinCap parseBundleDir pkToE? pkVecTag? pqSessionOf)
open LibsignalBinary.Proofs.Cli.MainBridge1 (
  ValidComp cStringOfBytes_pathBytes cStringOfBytes_static filesFold_entries_of_flat
  normalizePath_single revLookup revLookup_append splitSlash_single validComp_storeDirs
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  bundleFilesFlat_publicBundle flatTwoTierFiles_pqInputsFor isSameAccountBool_validPair
  loadableFile_coins loadableFiles_encodeDirFor parseCliAddress_validCliAddress reachPqFor_invCli
  reachPqFor_topStateTight serviceIdParse_validCliName validCliAddress_of_pair validComp_rootFiles
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  RcsSeedInv SessionDataBounded SessionDataParts bundleAllValidRead_pqInitFor bundleDataOfFields
  chainsOk_of_hsEvalDhRatchetStep chainsOk_of_ratEvalDhRatchetStep chainsOk_of_rcsSeedInv
  dirGetOpt_pqInputsFor dirValidRead_pqInputsFor reachPqFor_encodeRecord_le_1209331_of_eq
  reachPqFor_session_clone_bounds readBundleData?_eq_some_of_parse_publicBundleFor
  sessionDataBounded_initBuildSessionState sessionDataBounded_of_parts sessionDataParts_applyOtrProto
  sessionDataParts_bobInit sessionDataParts_hsTryDecrypt sessionDataParts_ratTryDecrypt
  sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  CliProtocolFullLawsFor bytesToKey_keyToBytes32 commit_peer_session_fsView_for
  decodeIdentityKey_serialize deserialize_djbKey evalDhRatchetStep_eq evalLoadSession_pqInputsFor
  ext_dirGetOpt_nil ext_dirValidRead_nil keyToBytes32_bytesToKey32 mut_exec_bind mut_exec_liftE
  mut_exec_onRatchet pksmParse_bounds prostKey_len_one prostVarint_eq_encodeVarint
  prostVarint_len_one reachPqFor_of_messageEncrypt reachPqFor_of_tryDecrypt
  reachPqFor_spqr_send_some_or_panic sendPanicsB_eq_sendPanicsPureB send_fst_coinsTapePad_64
  serializeAddrs_expected_for serializeAddrs_send_for signalMessage_tryFrom_bounds
  storesEval_pqInputsFor varintAux_len_le
)

/-! ## 1. Pure Helpers, `sessDeserBounded_pqInputsFor`, & `try_decrypt_with_state` Bridge -/

theorem eq_self_ex {α : Type} (x : α) : ∃ y, x = y := ⟨x, rfl⟩
theorem identityKey_beq_eq_decide (k1 k2 : IdentityKey) : (k1 == k2) = decide (k1 = k2) := by
  rcases k1 with ⟨⟨_⟩⟩; rcases k2 with ⟨⟨_⟩⟩; simp [BEq.beq]
theorem nil_dirs_bundle : ∀ d ∈ ([] : List String), d = bundleDir := nofun
theorem bundleFlat_nil : BundleFilesFlatRaw [] := nofun

private theorem bytesOfString_validCliName_length {a : Address} (h : ValidCliAddress a) :
    (bytesOfString a.name).length = 36 := by simp [bytesOfString, isAciUuid_length h.1]

theorem sessDeserBounded_pqInputsFor {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {cmd : Cmd} {extra : List (String × List (BitVec 8))} {coins stdin bs : List (BitVec 8)}
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra)
    (hget0 : ExtDepsStoresLayout.dirGetOpt (initFsState (cliProcessInputs
        (pqInputsFor realPEParams aA aB st cmd extra coins stdin))).entries
      ExtDepsStoresLayout.sessionsDirBytes [] (addressTextBytes (bytesOfString (addrOfParty aA aB st.party.other).name)
        (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device)) = some bs)
    (hne : bs ≠ []) :
    sops.sessDeserBounded bs := by
  have hget := (dirGetOpt_pqInputsFor (coins := coins) (stdin := stdin) hpair hdom hextra_d hextra_f).2.2.2.2.1
  rw [ext_dirGetOpt_nil] at hget0; change dirGetOpt _ sessionsDirBytes [] _ = some bs at hget0
  rw [hget] at hget0
  cases hs : st.session with
  | none => rw [hs] at hget0; injection hget0 with h; exact absurd h.symm hne
  | some xg =>
    rcases xg with ⟨x, g⟩; rw [hs] at hget0; injection hget0 with h; subst h
    obtain ⟨⟨_, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
    exact hlaws.sessDeserBounded_record hR hsess

private theorem recordError_ne_panic {ty : MessageType} {e : SignalProtocolError} (h : e ≠ .panic) :
    SessionState.recordError ty e ≠ .panic := by
  intro hp; unfold SessionState.recordError at hp; cases e <;> (try exact h rfl) <;> cases hp

private theorem modAfter_err {x : RecordExtras} {g : GhostState (List (BitVec 8))} {e : SignalProtocolError}
    {s : SessionState (List (BitVec 8))} {hsAfter : HrmEval (List (BitVec 8) × ProtoSessionData)}
    (hnp : e ≠ .panic) (herr : hsAfter = .err) :
    match ((Except.error e : Except SignalProtocolError (List (BitVec 8))), s) with
    | (.ok pt, s') => hsAfter = .ok (pt, .ofSession (pqSessionOf x { g with session := s' }))
    | (.error .panic, _) => hsAfter = .panic | (.error _, _) => hsAfter = .err := by
  cases e <;> first | exact herr | exact absurd rfl hnp

private theorem liftE_err_exec (e : SignalProtocolError)
    (f : List (BitVec 8) → Mut (SessionState (List (BitVec 8))) (List (BitVec 8)))
    (s : SessionState (List (BitVec 8))) : Mut.exec (liftE (.error e) >>= f) s = (.error e, s) := rfl
private theorem liftE_ok_exec (pt : List (BitVec 8))
    (f : List (BitVec 8) → Mut (SessionState (List (BitVec 8))) (List (BitVec 8)))
    (s : SessionState (List (BitVec 8))) : Mut.exec (liftE (.ok pt) >>= f) s = Mut.exec (f pt) s := rfl
private theorem mut_exec_throw_bind {σ α β : Type} (e : SignalProtocolError) (f : α → Mut σ β) (s : σ) :
    Mut.exec (throw e >>= f) s = (.error e, s) := rfl

private theorem exec_trFromSessionState (s : SessionState (List (BitVec 8))) :
    Mut.exec TripleRatchet.fromSessionState s = match s.remoteIdentity with
      | none => (.error (.invalidSessionStructure .missingRemoteIdentity), { s with receiverChains := [], pqRatchetState := [] })
      | some rem => (.ok ⟨⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter, 25000⟩,
          s.pqRatchetState, s.localIdentity, rem⟩, { s with receiverChains := [], pqRatchetState := [] }) := by
  rcases s with ⟨_, _, _ | _, _, _, _, _, _, _⟩ <;> rfl

private noncomputable def tryDecryptTailFor (aA aB : Address) (sd : ProtoSessionData)
    (tr : TripleRatchet (List (BitVec 8))) (sm : SignalMessage) (msgType : MessageType) (P : Party)
    (rs1 : RatchetState) (ck : ChainKey) : HrmEval (List (BitVec 8) × ProtoSessionData) :=
  let (mkRes, rs2) := RatchetState.consumeMessageKey realCrypto.F sm.senderRatchetKey ck sm.counter msgType rs1
  match mkRes with
  | .error .panic => .panic | .error _ => .err
  | .ok mkg =>
    match recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet with
    | .error (.panic _) => .panic | .error (.err _) => .err
    | .ok spqrOut =>
      match recvKeyToSalt? spqrOut.key with
      | none => .panic | some salt =>
        let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
        let serAddrs := serializeProtocolAddresses uuidTryParse
          (bytesOfString (addrOfParty aA aB P.other).name) ((BitVec.ofNat 8 (addrOfParty aA aB P.other).device).zeroExtend 32)
          (bytesOfString (addrOfParty aA aB P).name) ((BitVec.ofNat 8 (addrOfParty aA aB P).device).zeroExtend 32)
        if !sm.verifyMacWithAddresses realCrypto.F serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey then .err
        else match aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey)) (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
          | none => .err | some pt => .ok (pt, { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state }
              sd with pendingPreKey := none, pendingKyberPreKey := none })

private theorem tryDecrypt_tail_eq_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    (x : RecordExtras) (g : GhostState (List (BitVec 8)))
    {remIk : IdentityKey} {tr : TripleRatchet (List (BitVec 8))} {s_taken : SessionState (List (BitVec 8))}
    (htr_rem : tr.remoteIdentityKey = remIk)
    (hs_id : s_taken.localIdentity = g.session.localIdentity ∧
      s_taken.remoteIdentity = g.session.remoteIdentity ∧ s_taken.sessionVersion = g.session.sessionVersion)
    (sm : SignalMessage) (msgType : MessageType) (rc : BitVec 256) (rs1 : RatchetState) (ck : ChainKey)
    (hens_ok : Mut.exec (TripleRatchet.onRatchet
      (RatchetState.ensureReceiverChain realCrypto sm.senderRatchetKey rc)) tr = (.ok ck, { tr with ratchet := rs1 })) :
    let sd := ProtoSessionData.ofSession (pqSessionOf x g)
    let hsAfter := tryDecryptTailFor aA aB (pops.trSessionAfter sd) tr sm msgType g.party rs1 ck
    let dec := Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) sm msgType rc) tr
    (match dec.1 with
     | .ok pt => hsAfter = .ok (pt, .ofSession (pqSessionOf x
         { g with session := (dec.2.applyToSessionState s_taken).clearUnacknowledgedPreKeyMessage }))
     | .error e => (SessionState.recordError msgType e = .panic → hsAfter = .panic) ∧
                   (SessionState.recordError msgType e ≠ .panic → hsAfter = .err)) ∧
    (msgType = .whisper →
      (match tryDecryptTailFor aA aB sd tr sm .whisper g.party rs1 ck with
       | .panic => HrmEval.panic | .err => HrmEval.err | .ok (pt, sd'') => HrmEval.ok (pt, sd'', tr.remoteIdentityKey)) =
      match hsAfter with | .panic => HrmEval.panic | .err => HrmEval.err | .ok (pt, sd'') => HrmEval.ok (pt, sd'', remIk)) := by
  intro sd hsAfter p; dsimp only [hsAfter, p, tryDecryptTailFor]
  set dec := Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams)
    ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) sm msgType rc) tr with hdec_def
  clear_value dec; unfold TripleRatchet.decrypt at hdec_def; dsimp only at hdec_def
  rw [mut_exec_bind, hens_ok] at hdec_def; dsimp only at hdec_def; rw [mut_exec_bind, mut_exec_onRatchet] at hdec_def
  rcases hmk : RatchetState.consumeMessageKey realCrypto.F sm.senderRatchetKey ck sm.counter msgType rs1 with ⟨e_mk | mkg, rs2⟩
  · have hmk' : Mut.exec (RatchetState.consumeMessageKey realCrypto.F sm.senderRatchetKey ck sm.counter msgType) rs1 = (.error e_mk, rs2) := hmk
    rw [hmk'] at hdec_def; dsimp only at hdec_def; rw [hdec_def]; dsimp only
    cases e_mk <;> refine ⟨⟨?_, ?_⟩, fun hmt => by subst hmt; rw [hmk]⟩ <;>
      first | (intro _; rfl) | (intro hp; exact absurd hp (recordError_ne_panic nofun)) |
        (intro hnp; exact False.elim (hnp (by cases msgType <;> rfl)))
  · have hmk' : Mut.exec (RatchetState.consumeMessageKey realCrypto.F sm.senderRatchetKey ck sm.counter msgType) rs1 = (.ok mkg, rs2) := hmk
    rw [hmk'] at hdec_def; dsimp only at hdec_def ⊢; rw [mut_exec_bind] at hdec_def
    have hg_tr : Mut.exec (get : Mut (TripleRatchet _) _) { tr with ratchet := rs2 } = (.ok { tr with ratchet := rs2 }, { tr with ratchet := rs2 }) := rfl
    rw [hg_tr] at hdec_def; dsimp only at hdec_def
    rw [show (pqxdhSpqrSession realPEParams).recvPanics = recvPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) from rfl,
        show (pqxdhSpqrSession realPEParams).recv = (toSpqrModel (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)).recv from rfl] at hdec_def
    unfold recvPanicsB toSpqrModel at hdec_def; dsimp only at hdec_def
    cases hrv : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet with
    | error spqrErr =>
      rw [hrv] at hdec_def
      cases spqrErr with
      | panic _ =>
        simp only [↓reduceIte, mut_exec_throw_bind] at hdec_def; rw [hdec_def]; dsimp only [SessionState.recordError]
        exact ⟨⟨fun _ => rfl, fun h => absurd rfl h⟩, fun hmt => by subst hmt; rw [hmk]⟩
      | err er =>
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hdec_def
        obtain ⟨isd, hisd⟩ := eq_self_ex er.isStateDecode
        cases isd <;> {
          rw [hisd] at hdec_def; dsimp only at hdec_def; simp only [mut_exec_throw_bind] at hdec_def; rw [hdec_def]; dsimp only
          exact ⟨⟨fun hp => absurd hp (recordError_ne_panic nofun), fun _ => rfl⟩, fun hmt => by subst hmt; rw [hmk]⟩ }
    | ok spqrOut =>
      rw [hrv] at hdec_def; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hdec_def
      obtain ⟨salt, hsalt⟩ := Option.isSome_iff_exists.mp (recv_key_valid (spqrDeps realCrypto.F realPqxdhPrims.K) realCrypto.F tr.pqrState sm.pqRatchet hrv)
      rw [hsalt] at hdec_def ⊢; dsimp only at hdec_def ⊢
      have hmkg_eq : evalMkgGenerateKeys realCrypto.F (.seed mkg) salt = mkg.generateKeys realCrypto.F salt := rfl
      rw [hmkg_eq, serializeAddrs_expected_for realPEParams aA aB hpair g.party]
      obtain ⟨macOk, hmac⟩ := eq_self_ex (sm.verifyMacWithAddresses realCrypto.F
        ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party)
        tr.remoteIdentityKey tr.localIdentityKey (mkg.generateKeys realCrypto.F salt).macKey)
      cases macOk with
      | false =>
        rw [hmac] at hdec_def ⊢; simp only [Bool.not_false, ↓reduceIte, mut_exec_throw_bind] at hdec_def
        rw [hdec_def]; dsimp only [Bool.not_false, ↓reduceIte]
        exact ⟨⟨fun hp => absurd hp (recordError_ne_panic nofun), fun _ => rfl⟩,
          fun hmt => by subst hmt; rw [hmk]; dsimp only; rw [hmkg_eq, hmac]; rfl⟩
      | true =>
        rw [hmac] at hdec_def ⊢; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdec_def ⊢
        rw [bytesToKey_keyToBytes32, bytesToBlock_blockToBytesLE]; rw [show realCrypto.D = aes256Dec from rfl] at hdec_def
        obtain ⟨decOpt, hdec⟩ := eq_self_ex (aesCbcDecrypt aes256Dec (mkg.generateKeys realCrypto.F salt).cipherKey
          (mkg.generateKeys realCrypto.F salt).iv sm.ciphertext)
        cases decOpt with
        | none =>
          rw [hdec] at hdec_def ⊢; dsimp only at hdec_def ⊢; rw [hdec_def]
          exact ⟨⟨fun hp => absurd hp (recordError_ne_panic nofun), fun _ => rfl⟩, fun hmt => by
            subst hmt; rw [hmk]; dsimp only; rw [hmkg_eq, hmac]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [bytesToKey_keyToBytes32, bytesToBlock_blockToBytesLE, hdec]⟩
        | some pt =>
          rw [hdec] at hdec_def ⊢; dsimp only at hdec_def ⊢; simp only [mut_exec_bind] at hdec_def
          have hok_dec : dec = (.ok pt, { tr with ratchet := rs2, pqrState := spqrOut.state }) := hdec_def
          rw [hok_dec, hlaws.trSessionAfter_apply]; dsimp only
          have happly : ({ applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd with
              pendingPreKey := none, pendingKyberPreKey := none } : ProtoSessionData) =
            .ofSession (pqSessionOf x { g with session :=
              (({ tr with ratchet := rs2, pqrState := spqrOut.state }.applyToSessionState s_taken).clearUnacknowledgedPreKeyMessage) }) := by
            dsimp only [sd, applyTrProto, ProtoSessionData.ofSession, pqSessionOf, TripleRatchet.applyToSessionState, SessionState.clearUnacknowledgedPreKeyMessage]
            simp only [hs_id.1, hs_id.2.1, hs_id.2.2, Bool.false_eq_true, ↓reduceIte, Option.map_none]
          rw [happly]; refine ⟨rfl, fun hmt => ?_⟩
          subst hmt; rw [hmk]; dsimp only; rw [hmkg_eq, hmac]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [bytesToKey_keyToBytes32, bytesToBlock_blockToBytesLE, hdec]; dsimp only; rw [happly, htr_rem]

private theorem ratTryDecryptTail_eq (aA aB : Address) (sd : ProtoSessionData)
    (tr : TripleRatchet (List (BitVec 8))) (sm : SignalMessage) (P : Party) (rs1 : RatchetState) (ck : ChainKey) :
    ((let (mkRes, rs2) := RatchetState.consumeMessageKey realCrypto.F sm.senderRatchetKey ck sm.counter .whisper rs1
     match mkRes with
     | .error .panic => .panic | .error _ => .err
     | .ok mkg =>
       match recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet with
       | .error (.panic _) => .panic | .error (.err _) => .err
       | .ok spqrOut =>
         match recvKeyToSalt? spqrOut.key with
         | none => .panic | some salt =>
           let mks := evalMkgGenerateKeys realCrypto.F (.seed mkg) salt
           let serAddrs := serializeProtocolAddresses uuidTryParse
             (bytesOfString (addrOfParty aA aB P.other).name) ((BitVec.ofNat 8 (addrOfParty aA aB P.other).device).zeroExtend 32)
             (bytesOfString (addrOfParty aA aB P).name) ((BitVec.ofNat 8 (addrOfParty aA aB P).device).zeroExtend 32)
           if !sm.verifyMacWithAddresses realCrypto.F serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey then .err
           else match aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey)) (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
             | none => .err | some pt => .ok (pt, { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state }
                 sd with pendingPreKey := none, pendingKyberPreKey := none }, tr.remoteIdentityKey)) : HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey)) =
    match tryDecryptTailFor aA aB sd tr sm .whisper P rs1 ck with
    | .panic => .panic | .err => .err | .ok (pt, sd'') => .ok (pt, sd'', tr.remoteIdentityKey) := by
  dsimp only [tryDecryptTailFor]
  rcases RatchetState.consumeMessageKey realCrypto.F sm.senderRatchetKey ck sm.counter .whisper rs1 with ⟨e | mkg, rs2⟩
  · cases e <;> rfl
  · dsimp only
    cases recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) tr.pqrState sm.pqRatchet with
    | error e => cases e <;> rfl
    | ok spqrOut =>
      dsimp only
      cases recvKeyToSalt? spqrOut.key with
      | none => rfl
      | some salt =>
        dsimp only; split_ifs
        · rfl
        · cases aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 (evalMkgGenerateKeys realCrypto.F (.seed mkg) salt).cipherKey))
            (bytesToBlock (blockToBytesLE (evalMkgGenerateKeys realCrypto.F (.seed mkg) salt).iv)) sm.ciphertext <;> rfl

theorem evalTryDecrypt_eq_tryDecryptFromRecord_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    (x : RecordExtras) (g : GhostState (List (BitVec 8)))
    (hcl : SenderChainClamped g.session.senderChain)
    {remIk : IdentityKey} (hrem : g.session.remoteIdentity = some remIk)
    (sm : SignalMessage) (msgType : MessageType) (rc : BitVec 256)
    (hver : (if g.session.sessionVersion == 0#32 then 2#32 else g.session.sessionVersion) = sm.messageVersion.zeroExtend 32) :
    let sd := ProtoSessionData.ofSession (pqSessionOf x g)
    let rName := bytesOfString (addrOfParty aA aB g.party.other).name
    let rDev := BitVec.ofNat 8 (addrOfParty aA aB g.party.other).device
    let lName := bytesOfString (addrOfParty aA aB g.party).name
    let lDev := BitVec.ofNat 8 (addrOfParty aA aB g.party).device
    let hsRes := evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops
      sd sm msgType rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) (keyToBytes32 rc)
    let modRes := SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) sm msgType rc g.session
    (match modRes with
     | (.ok pt, s') => hsRes = .ok (pt, .ofSession (pqSessionOf x { g with session := s' }))
     | (.error .panic, _) => hsRes = .panic
     | (.error _, _) => hsRes = .err) ∧
    (msgType = .whisper →
      RatchetDefs.evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd sm rName rDev lName lDev (keyToBytes32 rc) =
      match hsRes with | .panic => .panic | .err => .err | .ok (pt, sd'') => .ok (pt, sd'', remIk)) := by
  intro sd rName rDev lName lDev hsRes modRes
  have hloc_dec : decodeIdentityKey sd.localIdentityPublic = .ok g.session.localIdentity := decodeIdentityKey_serialize _
  have hrem_ne : sd.remoteIdentityPublic.isEmpty = false := by dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; rw [hrem]; rfl
  have hrem_dec : decodeIdentityKey sd.remoteIdentityPublic = .ok remIk := by
    dsimp only [sd, ProtoSessionData.ofSession, pqSessionOf]; rw [hrem]; exact decodeIdentityKey_serialize remIk
  have hself_hs : evalIsSelfSend sd lName rName = false := by
    unfold evalIsSelfSend; rw [hloc_dec, hrem_ne, hrem_dec]; dsimp only
    exact isSameAccountBool_validPair hpair g.party g.session.localIdentity remIk
  have hver_nat : ¬ (g.session.version.toNat ≠ sm.messageVersion.toNat) := by
    intro hne; apply hne; unfold SessionState.version
    have hv' : (if g.session.sessionVersion = 0 then 2 else g.session.sessionVersion) = sm.messageVersion.zeroExtend 32 := by
      by_cases h0 : g.session.sessionVersion = 0 <;> simp_all
    rw [hv', BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := sm.messageVersion.isLt; omega)]
  dsimp only [hsRes, modRes]
  unfold evalTryDecryptWithState RatchetDefs.evalTryDecryptWithState SessionState.tryDecryptFromRecord
  dsimp only; simp only [hver_nat, ↓reduceIte, hself_hs, hloc_dec, hrem_ne, hrem_dec, Bool.false_eq_true, Except.map]
  dsimp only [sd, rName, rDev, lName, lDev]
  simp only [isSameAccountBool_validPair hpair g.party g.session.localIdentity remIk, hlaws.trExtract_false x g hcl, hlaws.consumeMkEval_eq, hlaws.verifyMacEval_eq, hlaws.commitSpqrState_eq, ↓reduceIte]
  unfold SessionState.tryDecryptWithState; rw [mut_exec_bind]
  rcases htr0 : Mut.exec TripleRatchet.fromSessionState g.session with ⟨e0 | tr, s_taken⟩
  · dsimp only
    have he0_np : e0 ≠ .panic := by rw [exec_trFromSessionState, hrem] at htr0; cases htr0
    exact ⟨modAfter_err (recordError_ne_panic he0_np) rfl, fun _ => rfl⟩
  · dsimp only
    have htr_eq := htr0; rw [exec_trFromSessionState, hrem] at htr_eq
    injection htr_eq with h1 hs1; injection h1 with h1'
    have htr_rem : tr.remoteIdentityKey = remIk := by rw [← h1']
    have hs_id : s_taken.localIdentity = g.session.localIdentity ∧
        s_taken.remoteIdentity = g.session.remoteIdentity ∧ s_taken.sessionVersion = g.session.sessionVersion := by
      rw [← hs1]; exact ⟨rfl, hrem.symm, rfl⟩
    have hg_rs : Mut.exec (get : Mut RatchetState _) tr.ratchet = (.ok tr.ratchet, tr.ratchet) := rfl
    cases hfnd : tr.ratchet.findReceiverChainKey sm.senderRatchetKey with
    | error e =>
      have he_np : e ≠ .panic := by
        unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex at hfnd
        cases hfi : List.findIdx? (fun c => c.senderRatchetKey == sm.senderRatchetKey) tr.ratchet.receiverChains with
        | none => simp [hfi] at hfnd
        | some idx =>
          have hlt := (List.findIdx?_eq_some_iff_findIdx_eq.mp hfi).1
          rw [hfi] at hfnd; dsimp only at hfnd; rw [List.getElem?_eq_getElem hlt] at hfnd
          obtain ⟨ckOpt, hck⟩ := eq_self_ex tr.ratchet.receiverChains[idx].chainKey
          cases ckOpt <;> simp only [hck] at hfnd
          · simp only [Except.error.injEq] at hfnd; rw [← hfnd]; decide
          · cases hfnd
      dsimp only [Except.toOption]
      have hdec_err : Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams)
          ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) sm msgType rc) tr = (.error e, tr) := by
        unfold TripleRatchet.decrypt RatchetState.ensureReceiverChain; dsimp only
        rw [mut_exec_bind, mut_exec_onRatchet, mut_exec_bind, hg_rs]; dsimp only; rw [mut_exec_bind, mut_exec_liftE, hfnd]
      rw [hdec_err, liftE_err_exec]; dsimp only
      exact ⟨modAfter_err (recordError_ne_panic he_np) rfl, fun _ => rfl⟩
    | ok optCk =>
      cases optCk with
      | some ck =>
        dsimp only [Except.toOption]
        obtain ⟨ht1, ht2⟩ := tryDecrypt_tail_eq_for hlaws hpair x g htr_rem hs_id sm msgType rc tr.ratchet ck (by
          rw [mut_exec_onRatchet]; unfold RatchetState.ensureReceiverChain
          rw [mut_exec_bind, hg_rs]; dsimp only; rw [mut_exec_bind, mut_exec_liftE, hfnd]; rfl)
        refine ⟨?_, fun hmt => (ratTryDecryptTail_eq aA aB sd tr sm g.party tr.ratchet ck).trans (ht2 hmt)⟩
        rcases hdec : Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams)
          ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) sm msgType rc) tr with ⟨e | pt, tr'⟩
        · rw [hdec] at ht1; dsimp only at ht1 ⊢; rw [liftE_err_exec]; dsimp only
          by_cases hp : SessionState.recordError msgType e = .panic
          · rw [hp]; exact ht1.1 hp
          · exact modAfter_err hp (ht1.2 hp)
        · rw [hdec] at ht1; dsimp only at ht1 ⊢; rw [liftE_ok_exec]; exact ht1
      | none =>
        dsimp only [Except.toOption]
        obtain ⟨hdh1, hdh2⟩ := evalDhRatchetStep_eq hlaws tr.ratchet sm.senderRatchetKey rc
        rw [hdh2, hdh1]
        rcases hstep : Mut.exec (RatchetState.dhRatchetStep realCrypto sm.senderRatchetKey rc) tr.ratchet with ⟨e_dh | ck, rs1⟩
        · dsimp only [Except.toOption, Option.map]
          have hdec_err : Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams)
              ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) sm msgType rc) tr = (.error e_dh, { tr with ratchet := rs1 }) := by
            unfold TripleRatchet.decrypt RatchetState.ensureReceiverChain; dsimp only
            rw [mut_exec_bind, mut_exec_onRatchet, mut_exec_bind, hg_rs]; dsimp only; rw [mut_exec_bind, mut_exec_liftE, hfnd]; dsimp only; rw [hstep]
          rw [hdec_err, liftE_err_exec]; dsimp only
          have hnp_dh : e_dh ≠ .panic := by
            unfold RatchetState.dhRatchetStep rootCreateChain at hstep; rw [mut_exec_bind, hg_rs] at hstep; dsimp only at hstep
            obtain ⟨scOpt, hsc⟩ := eq_self_ex tr.ratchet.senderChain
            cases scOpt <;> simp only [hsc] at hstep
            · injection hstep with he _; injection he with he'; rw [← he']; decide
            · rename_i sc; rw [mut_exec_bind, show RatchetState.takeRootKey.exec tr.ratchet = (.ok tr.ratchet.rootKey, { tr.ratchet with rootKey := 0 }) from rfl] at hstep; dsimp only at hstep
              obtain ⟨c1, hc1⟩ := eq_self_ex (createChain realCrypto.F realCrypto.X tr.ratchet.rootKey sm.senderRatchetKey.bytes sc.ratchetKey.privateKey.bytes)
              cases c1 <;> rw [hc1, mut_exec_bind, mut_exec_liftE] at hstep
              · simp only [Prod.mk.injEq, Except.error.injEq] at hstep; rw [← hstep.1]; decide
              · rename_i p1; dsimp only at hstep
                obtain ⟨c2, hc2⟩ := eq_self_ex (createChain realCrypto.F realCrypto.X p1.1 sm.senderRatchetKey.bytes (KeyPair.generate realCrypto rc).privateKey.bytes)
                cases c2 <;> rw [hc2, mut_exec_bind, mut_exec_liftE] at hstep
                · simp only [Prod.mk.injEq, Except.error.injEq] at hstep; rw [← hstep.1]; decide
                · cases hstep
          exact ⟨modAfter_err (recordError_ne_panic hnp_dh) rfl, fun _ => rfl⟩
        · dsimp only [Except.toOption, Option.map]
          obtain ⟨ht1, ht2⟩ := tryDecrypt_tail_eq_for hlaws hpair x g htr_rem hs_id sm msgType rc rs1 ck (by
            rw [mut_exec_onRatchet]; unfold RatchetState.ensureReceiverChain
            rw [mut_exec_bind, hg_rs]; dsimp only; rw [mut_exec_bind, mut_exec_liftE, hfnd]; dsimp only; rw [hstep])
          refine ⟨?_, fun hmt => (ratTryDecryptTail_eq aA aB sd tr sm g.party rs1 ck).trans (ht2 hmt)⟩
          rcases hdec : Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams)
            ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) sm msgType rc) tr with ⟨e | pt, tr'⟩
          · rw [hdec] at ht1; dsimp only at ht1 ⊢; rw [liftE_err_exec]; dsimp only
            by_cases hp : SessionState.recordError msgType e = .panic
            · rw [hp]; exact ht1.1 hp
            · exact modAfter_err hp (ht1.2 hp)
          · rw [hdec] at ht1; dsimp only at ht1 ⊢; rw [liftE_ok_exec]; exact ht1

/-! ## 2. `reachPqFor_senderChainClamped` & Private Ratchet Bridges -/

private theorem flatMap_blockToBytesLE_len : ∀ l : List Block, (l.flatMap blockToBytesLE).length = 16 * l.length
  | [] => rfl
  | b :: tl => by simp only [List.flatMap_cons, List.length_append, List.length_cons, flatMap_blockToBytesLE_len tl, show (blockToBytesLE b).length = 16 by simp [blockToBytesLE]]; omega

theorem signalMessage_new_len_le {F : ShaCompress} {ver : BitVec 8} {macK : BitVec 256}
    {addrs : Option (List (BitVec 8))} {rk : PublicKey} {ctr pctr : BitVec 32} {ptext pqMsg : List (BitVec 8)}
    {sIk rIk : IdentityKey} {k : AesKey} {iv : Block} (hpq : pqMsg.length ≤ 64) (haddr : ∀ a, addrs = some a → a.length ≤ 64) :
    (SignalMessage.new F protoSignalCodec ver macK addrs rk ctr pctr (aesCbcEncrypt aes256Enc k iv ptext) sIk rIk pqMsg).serialized.length ≤
      ptext.length + 512 := by
  have hct_len : (aesCbcEncrypt aes256Enc k iv ptext).length ≤ ptext.length + 16 := by
    unfold aesCbcEncrypt; rw [flatMap_blockToBytesLE_len, List.Vector.toList_length]; unfold nBlocks; omega
  have hbf (t : Nat) (o : Option (List (BitVec 8))) (m : Nat) (hkt : (encodeKey t .lengthDelimited).length = 1)
      (ho : ∀ v, o = some v → v.length ≤ m) : (encodeBytesField t o).length ≤ m + 11 := by
    cases o with | none => simp [encodeBytesField] | some v =>
      unfold encodeBytesField encodeVarint; rw [List.length_append, List.length_append, hkt]
      have := varintAux_len_le 10 (BitVec.ofNat 64 v.length); have := ho v rfl; omega
  have huf (t : Nat) (o : Option (BitVec 32)) (hkt : (encodeKey t .varint).length = 1) : (encodeUint32Field t o).length ≤ 11 := by
    cases o with | none => simp [encodeUint32Field] | some v =>
      unfold encodeUint32Field encodeVarint; rw [List.length_append, hkt]; have := varintAux_len_le 10 (v.zeroExtend 64); omega
  unfold SignalMessage.new
  have hmac_len := List.length_take_le 8 (hmacWith F (keyToBytes32 macK)
    ((macIds sIk rIk).toList ++ serializeContent protoSignalCodec ver rk ctr pctr (aesCbcEncrypt aes256Enc k iv ptext) pqMsg addrs))
  dsimp only [computeMac, hmacSha256Trunc8]; rw [List.length_append]
  have hsc : (serializeContent protoSignalCodec ver rk ctr pctr (aesCbcEncrypt aes256Enc k iv ptext) pqMsg addrs).length ≤ ptext.length + 300 := by
    unfold serializeContent protoSignalCodec; dsimp only; rw [List.length_cons]; simp only [encode, List.length_append]
    have := hbf 1 (some rk.serialize) 33 (by decide) (by rintro _ ⟨rfl⟩; simp [PublicKey.serialize])
    have := huf 2 (some ctr) (by decide); have := huf 3 (some pctr) (by decide)
    have := hbf 4 (some (aesCbcEncrypt aes256Enc k iv ptext)) (ptext.length + 16) (by decide) (by rintro _ ⟨rfl⟩; exact hct_len)
    have := hbf 5 (if pqMsg.isEmpty then none else some pqMsg) 64 (by decide) (by intro v hv; cases pqMsg.isEmpty <;> simp_all)
    have := hbf 6 addrs 64 (by decide) haddr; omega
  omega

private theorem exec_otrFromSessionState (s : SessionState (List (BitVec 8))) :
    Mut.exec OutgoingTripleRatchet.fromSessionState s = match s.senderChain with
      | none => (.error (.invalidSessionStructure .missingSenderChain), s)
      | some sc =>
        if 256 ≤ s.version.toNat then (.error (.invalidSessionStructure .versionTooLarge), { s with pqRatchetState := [] })
        else match s.remoteIdentity with
          | none => (.error (.invalidSessionStructure .missingRemoteIdentity), { s with pqRatchetState := [] })
          | some rem => (.ok ⟨sc.ratchetKey, sc.chainKey, s.previousCounter, s.pqRatchetState,
              BitVec.ofNat 8 s.version.toNat, s.localIdentity, rem⟩, { s with pqRatchetState := [] }) := by
  rcases s with ⟨sv, lid, rid, rk, pc, _ | sc, rcs, ppk, pqs⟩
  · rfl
  · unfold OutgoingTripleRatchet.fromSessionState
    simp only [mut_exec_bind, show (get : Mut (SessionState (List (BitVec 8))) _).exec _ = (.ok _, _) from rfl,
      show SessionState.takePqRatchetState.exec ⟨sv, lid, rid, rk, pc, some sc, rcs, ppk, pqs⟩ = (.ok pqs, ⟨sv, lid, rid, rk, pc, some sc, rcs, ppk, []⟩) from rfl]
    rw [show (⟨sv, lid, rid, rk, pc, some sc, rcs, ppk, ([] : List (BitVec 8))⟩ : SessionState _).version =
        (⟨sv, lid, rid, rk, pc, some sc, rcs, ppk, pqs⟩ : SessionState _).version from rfl]
    by_cases hv : 256 ≤ (⟨sv, lid, rid, rk, pc, some sc, rcs, ppk, pqs⟩ : SessionState _).version.toNat <;> simp only [hv, ↓reduceIte]
    · rfl
    · rcases rid with _ | rem <;> rfl

private theorem otrFromSessionState_pqrState {s : SessionState (List (BitVec 8))}
    {otr : OutgoingTripleRatchet (List (BitVec 8))}
    (h : (Mut.exec OutgoingTripleRatchet.fromSessionState s).1 = .ok otr) :
    otr.pqrState = s.pqRatchetState := by
  rcases s with ⟨sv, lid, rid, rk, pc, _ | sc, rcs, ppk, pqs⟩
  · nomatch h
  · unfold OutgoingTripleRatchet.fromSessionState at h
    simp only [mut_exec_bind, show (get : Mut (SessionState _) _).exec _ = (.ok _, _) from rfl,
      show SessionState.takePqRatchetState.exec ⟨sv, lid, rid, rk, pc, some sc, rcs, ppk, pqs⟩ =
        (.ok pqs, ⟨sv, lid, rid, rk, pc, some sc, rcs, ppk, []⟩) from rfl] at h
    split at h
    · nomatch h
    · rcases rid with _ | rem <;> simp only at h
      · nomatch h
      · injection h with h'; rw [← h']

private theorem applyOtrProto_pqSessionOf (otr : OutgoingTripleRatchet (List (BitVec 8)))
    (x : RecordExtras) (g : GhostState (List (BitVec 8))) (hsc : g.session.senderChain.isSome) :
    applyOtrProto otr (.ofSession (pqSessionOf x g)) =
      .ofSession (pqSessionOf x { g with session := otr.applyToSessionState { g.session with pqRatchetState := [] } }) := by
  cases h : g.session.senderChain with
  | none => simp [h] at hsc
  | some _ => cases g.session.pendingPreKey <;> simp [applyOtrProto, applyOtrChain, ProtoSessionData.ofSession, pqSessionOf, OutgoingTripleRatchet.applyToSessionState, ProtoChainData.ofSenderChain, h]

private theorem mut_exec_pure_cl {σ α : Type} (a : α) (s : σ) : Mut.exec (pure a : Mut σ α) s = (.ok a, s) := rfl
private theorem mut_exec_throw_cl {σ α : Type} (e : SignalProtocolError) (s : σ) : Mut.exec (throw e : Mut σ α) s = (.error e, s) := rfl
private theorem mut_exec_get_cl {σ : Type} (s : σ) : Mut.exec (get : Mut σ σ) s = (.ok s, s) := rfl
private theorem mut_exec_set_cl {σ : Type} (s' s : σ) : Mut.exec (set s' : Mut σ Unit) s = (.ok (), s') := rfl
private theorem mut_exec_modify_cl {σ : Type} (f : σ → σ) (s : σ) : Mut.exec (modify f : Mut σ Unit) s = (.ok (), f s) := rfl
private theorem mut_exec_modifyGet_cl {σ α : Type} (f : σ → α × σ) (s : σ) : Mut.exec (modifyGet f : Mut σ α) s = (.ok (f s).1, (f s).2) := rfl

private theorem mut_bind_preserves {σ α β : Type} (P : σ → Prop) (m : Mut σ α) (f : α → Mut σ β) (s : σ)
    (hm : P (Mut.exec m s).2) (hf : ∀ a s1, P s1 → P (Mut.exec (f a) s1).2) : P (Mut.exec (m >>= f) s).2 := by
  rw [mut_exec_bind]; cases h : Mut.exec m s with
  | mk r s' => rw [h] at hm; cases r with | error _ => exact hm | ok a => exact hf a s' hm

private theorem advanceChain_sc (F : ShaCompress) (their : PublicKey) (counter : BitVec 32) :
    ∀ (fuel : Nat) (ck : ChainKey) (r : RatchetState),
      (Mut.exec (RatchetState.advanceChain F their counter fuel ck) r).2.senderChain = r.senderChain
  | 0, _, _ => rfl
  | fuel + 1, ck, r => by
    unfold RatchetState.advanceChain; split_ifs
    · have hss : (Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) r).2.senderChain = r.senderChain := by
        unfold RatchetState.storeSkippedKey; rw [mut_exec_bind, mut_exec_get_cl]; dsimp only
        cases r.findReceiverChainIndex their with | none => rfl | some idx =>
          dsimp only; cases r.receiverChains[idx]? with | none => rfl | some _ => dsimp only; rw [mut_exec_set_cl]
      refine mut_bind_preserves (fun s => s.senderChain = r.senderChain) _ _ r hss (fun _ s1 hs1 => ?_)
      rw [mut_exec_bind, mut_exec_liftE]
      cases ck.nextChainKey F with | error _ => exact hs1 | ok ck' => exact (advanceChain_sc F their counter fuel ck' s1).trans hs1
    · rfl

private theorem onRatchet_snd_sc {PQ α : Type} (m : Mut RatchetState α) (t : TripleRatchet PQ) :
    (Mut.exec (TripleRatchet.onRatchet m) t).2.ratchet.senderChain = (Mut.exec m t.ratchet).2.senderChain := by
  unfold TripleRatchet.onRatchet zoom; rw [mut_exec_bind, mut_exec_get_cl]; dsimp only; rw [mut_exec_bind, mut_exec_set_cl]; dsimp only; rw [mut_exec_liftE]

private theorem tryDecryptFromRecord_clamped {PQ PQC : Type} [Inhabited PQ]
    (C : Crypto) (spqr : Spqr PQ PQC) (expected : Option (List (BitVec 8))) (m : SignalMessage)
    (msgType : MessageType) (coins : BitVec 256) (record : SessionState PQ)
    (hr : SenderChainClamped record.senderChain) :
    SenderChainClamped (SessionState.tryDecryptFromRecord C spqr expected m msgType coins record).2.senderChain := by
  have hens (r : RatchetState) (hrc : SenderChainClamped r.senderChain) :
      SenderChainClamped (Mut.exec (RatchetState.ensureReceiverChain C m.senderRatchetKey coins) r).2.senderChain := by
    unfold RatchetState.ensureReceiverChain; rw [mut_exec_bind, mut_exec_get_cl]; dsimp only; rw [mut_exec_bind, mut_exec_liftE]
    cases r.findReceiverChainKey m.senderRatchetKey with
    | error _ => exact hrc
    | ok opt => cases opt with
      | some _ => exact hrc
      | none =>
        dsimp only; unfold RatchetState.dhRatchetStep RatchetState.takeRootKey; rw [mut_exec_bind, mut_exec_get_cl]; dsimp only
        cases r.senderChain with | none => rw [mut_exec_throw_cl]; exact hrc | some sc =>
          dsimp only; rw [mut_exec_bind, mut_exec_modifyGet_cl]; dsimp only; rw [mut_exec_bind, mut_exec_liftE]
          cases rootCreateChain C r.rootKey m.senderRatchetKey sc.ratchetKey.privateKey with | error _ => exact hrc | ok p1 =>
            dsimp only; rw [mut_exec_bind, mut_exec_liftE]
            cases rootCreateChain C p1.1 m.senderRatchetKey (KeyPair.generate C coins).privateKey with | error _ => exact hrc | ok _ =>
              dsimp only; rw [mut_exec_bind, mut_exec_modify_cl]; dsimp only; rw [mut_exec_pure_cl]
              rintro sc' ⟨rfl⟩; exact privateKeyClamped_keyPairGenerate C coins
  have hcmk (ck : ChainKey) (r : RatchetState) :
      (Mut.exec (RatchetState.consumeMessageKey C.F m.senderRatchetKey ck m.counter msgType) r).2.senderChain = r.senderChain := by
    unfold RatchetState.consumeMessageKey; dsimp only; split_ifs
    · have hts : (Mut.exec (RatchetState.takeSkippedKey m.senderRatchetKey m.counter) r).2.senderChain = r.senderChain := by
        unfold RatchetState.takeSkippedKey; rw [mut_exec_bind, mut_exec_get_cl]; dsimp only
        cases r.findReceiverChainIndex m.senderRatchetKey with | none => rfl | some idx =>
          dsimp only; cases r.receiverChains[idx]? with | none => rfl | some c =>
            dsimp only; cases c.messageKeys.findIdx? (fun mk => mk.counter == m.counter) with | none => rfl | some pos =>
              dsimp only; cases c.messageKeys[pos]? with | none => rfl | some _ => dsimp only; rw [mut_exec_bind, mut_exec_set_cl]; rfl
      refine mut_bind_preserves (fun s => s.senderChain = r.senderChain) _ _ r hts (fun opt _ hs1 => ?_)
      cases opt <;> exact hs1
    · rw [mut_exec_bind, mut_exec_get_cl]; dsimp only; split_ifs
      · rfl
      · refine mut_bind_preserves (fun s => s.senderChain = r.senderChain) _ _ r (advanceChain_sc C.F m.senderRatchetKey m.counter _ ck r) fun ck1 s1 hs1 => ?_
        rw [mut_exec_bind, mut_exec_liftE]; cases ck1.nextChainKey C.F with | error _ => exact hs1 | ok ck2 =>
          dsimp only; rw [mut_exec_bind]
          cases hset : Mut.exec (RatchetState.setReceiverChainKey m.senderRatchetKey ck2) s1 with
          | mk res s2 =>
            have hs2 : s2.senderChain = s1.senderChain := by
              have : (Mut.exec (RatchetState.setReceiverChainKey m.senderRatchetKey ck2) s1).2.senderChain = s1.senderChain := by
                unfold RatchetState.setReceiverChainKey; rw [mut_exec_bind, mut_exec_get_cl]; dsimp only
                cases s1.findReceiverChainIndex m.senderRatchetKey with | none => rfl | some idx =>
                  dsimp only; cases s1.receiverChains[idx]? with | none => rfl | some _ => dsimp only; rw [mut_exec_set_cl]
              rw [hset] at this; exact this
            cases res <;> exact hs2.trans hs1
  unfold SessionState.tryDecryptFromRecord; split_ifs
  · exact hr
  · unfold SessionState.tryDecryptWithState TripleRatchet.fromSessionState SessionState.takeRatchetState SessionState.takePqRatchetState
    rw [mut_exec_bind, mut_exec_bind, mut_exec_modifyGet_cl]; dsimp only; rw [mut_exec_bind, mut_exec_modifyGet_cl]; dsimp only
    rw [mut_exec_bind, mut_exec_get_cl]; dsimp only
    cases record.remoteIdentity with | none => rw [mut_exec_throw_cl]; exact hr | some rem =>
      rw [mut_exec_pure_cl]; dsimp only
      set t0 : TripleRatchet PQ := ⟨⟨record.rootKey, record.senderChain, record.receiverChains,
        record.previousCounter, CryptoGames.LibsignalSession.maxForwardJumps⟩, record.pqRatchetState, record.localIdentity, rem⟩
      have hcl : SenderChainClamped (Mut.exec (TripleRatchet.decrypt C spqr expected m msgType coins) t0).2.ratchet.senderChain := by
        unfold TripleRatchet.decrypt; dsimp only
        refine mut_bind_preserves (fun s => SenderChainClamped s.ratchet.senderChain) _ _ t0
          (by rw [onRatchet_snd_sc]; exact hens t0.ratchet hr) fun ck t1 ht1 =>
          mut_bind_preserves (fun s => SenderChainClamped s.ratchet.senderChain) _ _ t1
            (by rw [onRatchet_snd_sc, hcmk ck t1.ratchet]; exact ht1) fun mkg t2 ht2 => ?_
        rw [mut_exec_bind, mut_exec_get_cl]; dsimp only; split_ifs
        · rw [mut_exec_bind, mut_exec_throw_cl]; exact ht2
        · cases spqr.recv t2.pqrState m.pqRatchet with
          | error b => cases b <;> (dsimp only; rw [mut_exec_bind, mut_exec_throw_cl]; exact ht2)
          | ok pair =>
            dsimp only; rw [mut_exec_bind, mut_exec_pure_cl]; dsimp only; split_ifs
            · rw [mut_exec_bind, mut_exec_throw_cl]; exact ht2
            · cases aesCbcDecrypt C.D (mkg.generateKeys C.F pair.2).cipherKey (mkg.generateKeys C.F pair.2).iv m.ciphertext with
              | none => rw [mut_exec_throw_cl]; exact ht2 | some _ => dsimp only; rw [mut_exec_bind, mut_exec_modify_cl]; exact ht2
      cases hdec : Mut.exec (TripleRatchet.decrypt C spqr expected m msgType coins) t0 with
      | mk rDec _ =>
        rw [hdec] at hcl; cases rDec with
        | error _ => rw [mut_exec_bind, mut_exec_liftE]; exact hr
        | ok _ => rw [mut_exec_bind, mut_exec_liftE]; dsimp only; rw [mut_exec_bind, mut_exec_modify_cl]; exact hcl

theorem reachPqFor_senderChainClamped
    {W : PEParams} {aA aB : Address} {me : LocalIdentity} {x : RecordExtras} {g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g) :
    SenderChainClamped g.session.senderChain := by
  induction hR with
  | initiate X P me0 b t x0 g0 hinit =>
    unfold initiateState at hinit
    cases hik : SignalPqxdh.Model.initiateKeys (modelPrims X W) (initiateInput W me0 b t) with
    | none => simp [hik] at hinit
    | some pair =>
      rcases pair with ⟨dk, _⟩; simp only [hik] at hinit
      cases his : initializeInitiatorSession W.C (pqxdhSpqrSession W)
            ⟨(keyPairOf W.C me0.idPriv).publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
            (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey))
            (bytesToKey32 (ofU8 dk.pqrKey)) (bytesToKey32 ((t.toList.drop 160).take 32)) with
      | error _ => simp [his] at hinit
      | ok st =>
        simp only [his, Option.some.injEq, Prod.mk.injEq] at hinit; rcases hinit with ⟨_, rfl⟩
        unfold initializeInitiatorSession at his; simp only [Bind.bind, Except.bind] at his
        cases hrc : rootCreateChain W.C (bytesToKey32 (ofU8 dk.rootKey)) ⟨b.spkPub⟩
              (KeyPair.generate W.C (bytesToKey32 ((t.toList.drop 160).take 32))).privateKey with
        | error _ => simp [hrc] at his
        | ok _ =>
          simp only [hrc, Pure.pure, Except.pure, Except.ok.injEq] at his; subst his; intro sc hsc
          simp only [SessionState.setUnacknowledgedPreKeyMessage, SessionState.setSenderChain, Option.some.injEq] at hsc
          subst hsc; exact privateKeyClamped_keyPairGenerate W.C _
  | recvPrekey X P me0 k m rc x0 g0 pt hrecv =>
    unfold recvPrekeyStateFor at hrecv
    cases hsm : SignalMessage.tryFrom protoSignalCodec m.inner with
    | error _ => simp [hsm] at hrecv
    | ok inner =>
      simp only [hsm] at hrecv; split_ifs at hrecv
      · simp at hrecv
      · cases hak : SignalPqxdh.Model.acceptKeys (modelPrims X W) (acceptInput W me0 k m) with
        | none => simp [hak] at hrecv
        | some dk =>
          simp only [hak] at hrecv
          set st0 := initializeRecipientSession (pqxdhSpqrSession W)
            ⟨(keyPairOf W.C me0.idPriv).publicKey⟩ ⟨⟨m.idPub⟩⟩ (keyPairOf W.C k.spkPriv)
            (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey)) (bytesToKey32 (ofU8 dk.pqrKey))
          have hcl1 := tryDecryptFromRecord_clamped W.C (pqxdhSpqrSession W)
            ((pqxdhSessionParamsFor W aA aB).expectedAddrs P) inner .preKey rc st0 fun sc hsc => by
              simp only [st0, initializeRecipientSession, SessionState.setSenderChain, Option.some.injEq] at hsc
              subst hsc; exact privateKeyClamped_keyPairOf W.C k.spkPriv
          cases hdec : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
                ((pqxdhSessionParamsFor W aA aB).expectedAddrs P) inner .preKey rc st0 with
          | mk res _ =>
            rw [hdec] at hcl1; cases res with
            | error e => cases e <;> simp [hdec] at hrecv
            | ok _ => simp only [hdec, Option.some.injEq, Prod.mk.injEq] at hrecv; rcases hrecv with ⟨_, rfl, _⟩; exact hcl1
  | @send me0 x0 g0 m r _ _ ih =>
    unfold Params.send
    have hcl : SenderChainClamped (SessionState.messageEncrypt (pqxdhSessionParamsFor W aA aB).C
        (pqxdhSessionParamsFor W aA aB).codec (pqxdhSessionParamsFor W aA aB).spqr
        ((pqxdhSessionParamsFor W aA aB).sendAddrs g0.party) m r g0.session).2.senderChain := by
      unfold SessionState.messageEncrypt OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState
      rw [mut_exec_bind, mut_exec_get_cl]; dsimp only
      cases hsc : g0.session.senderChain with | none => rw [mut_exec_throw_cl]; exact ih | some sc =>
        dsimp only; rw [mut_exec_bind, mut_exec_modifyGet_cl]; dsimp only; rw [mut_exec_bind, mut_exec_get_cl]; dsimp only; split_ifs
        · rw [mut_exec_bind, mut_exec_throw_cl]; exact ih
        · cases g0.session.remoteIdentity with | none => rw [mut_exec_throw_cl]; exact ih | some _ =>
            rw [mut_exec_pure_cl]; dsimp only
            cases Mut.exec (OutgoingTripleRatchet.encrypt _ _ _ m _ r) _ with | mk rEnc _ =>
              cases rEnc with | error _ => exact ih | ok _ =>
                intro sc' hsc'; simp only [OutgoingTripleRatchet.applyToSessionState, hsc, Option.map, Option.some.injEq] at hsc'
                subst hsc'; exact ih sc hsc
    cases h : SessionState.messageEncrypt (pqxdhSessionParamsFor W aA aB).C
          (pqxdhSessionParamsFor W aA aB).codec (pqxdhSessionParamsFor W aA aB).spqr
          ((pqxdhSessionParamsFor W aA aB).sendAddrs g0.party) m r g0.session with
    | mk res _ => rw [h] at hcl; cases res <;> [exact ih; exact hcl]
  | @recv me0 x0 g0 g' c rc r _ _ hrcv ih =>
    unfold Params.receive at hrcv
    cases hsm : SignalMessage.tryFrom (pqxdhSessionParamsFor W aA aB).codec c with
    | error _ => simp [hsm] at hrcv
    | ok msg =>
      simp only [hsm] at hrcv
      have hcl := tryDecryptFromRecord_clamped (pqxdhSessionParamsFor W aA aB).C
        (pqxdhSessionParamsFor W aA aB).spqr ((pqxdhSessionParamsFor W aA aB).expectedAddrs g0.party)
        msg .whisper rc g0.session ih
      cases hdec : SessionState.tryDecryptFromRecord (pqxdhSessionParamsFor W aA aB).C
            (pqxdhSessionParamsFor W aA aB).spqr ((pqxdhSessionParamsFor W aA aB).expectedAddrs g0.party)
            msg .whisper rc g0.session with
      | mk res _ =>
        rw [hdec] at hcl; cases res with
        | error _ => simp [hdec] at hrcv
        | ok _ => simp only [hdec, Option.some.injEq, Prod.mk.injEq] at hrcv; rcases hrcv with ⟨rfl, _⟩; exact hcl

private theorem ratchetEnc_bridge_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    (ptext : List (BitVec 8)) (r : List.Vector (BitVec 8) 64) (hpt : ptext.length ≤ stdinCapBytes) :
    let inp := pqSendInputsFor realPEParams aA aB st ptext r
    let entries := (initFsState (cliProcessInputs inp)).entries
    let rName := bytesOfString (addrOfParty aA aB st.party.other).name
    let rDev := BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device
    let lName := bytesOfString (addrOfParty aA aB st.party).name
    let lDev := BitVec.ofNat 8 (addrOfParty aA aB st.party).device
    let evalRes := ratchetEncEval realCrypto.F realPqxdhPrims.K pops sops entries ptext rName rDev lName lDev [] [] [] r.toList
    ratchetEncDom realCrypto.F realPqxdhPrims.K pops sops entries ptext rName rDev lName lDev [] [] [] r.toList ∧
    (∀ cm c1 c2 c3, evalRes = .ok (cm, c1, c2, c3) → cmSerializedLen cm ≤ ptext.length + 65536) ∧
    (match pqSendModelFor realPEParams aA aB st ptext r.toList with
     | none => evalRes = .panic | some none => evalRes = .err
     | some (some (st', wire)) =>
       ∃ cm remIk x g',
         evalRes = .ok (cm, [], [(rName, remIk.publicKey.serialize)],
           [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => x) g')]) ∧
         encodeSendWire cm = wire ∧ st' = { st with peerId := some remIk, session := some (x, g') } ∧
         (encodeRecordUnderExtras (fun _ => x) g').length ≤ FS_SAFE_MAX_FILESIZE) := by
  intro inp entries rName rDev lName lDev evalRes
  have hcap_val : stdinCapBytes = 1048576 := rfl
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st)
    (cmd := .send (addrOfParty aA aB st.party.other)) (coins := r.toList) (stdin := ptext) hpair nil_dirs_bundle bundleFlat_nil
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom
    (cmd := .send (addrOfParty aA aB st.party.other)) (coins := r.toList) (stdin := ptext) nil_dirs_bundle bundleFlat_nil
  have hpeer := (storesEval_pqInputsFor hpair hdom
    (cmd := .send (addrOfParty aA aB st.party.other)) (coins := r.toList) (stdin := ptext) nil_dirs_bundle bundleFlat_nil).2.2.2.1
  have hp_len (Q : Party) : (bytesOfString (addrOfParty aA aB Q).name).length ≤ 8180 := by
    rw [bytesOfString_validCliName_length (validCliAddress_of_pair hpair Q)]; decide
  have hdom_enc : ratchetEncDom realCrypto.F realPqxdhPrims.K pops sops entries ptext rName rDev lName lDev [] [] [] r.toList := by
    refine ⟨hp_len _, hp_len _,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair _),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair _),
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 (addrOfParty aA aB st.party.other) (validCliAddress_of_pair hpair st.party.other) [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 (addrOfParty aA aB st.party.other) (validCliAddress_of_pair hpair st.party.other) [] nofun,
      by decide, by decide, fun bs hg hne => by
        dsimp only [entries, inp, rName, rDev, pqSendInputsFor] at hg
        exact sessDeserBounded_pqInputsFor (cmd := .send (addrOfParty aA aB st.party.other))
          (coins := r.toList) (stdin := ptext) hlaws hpair hdom nil_dirs_bundle bundleFlat_nil hg hne, ?_⟩
    intro prev curr hls; dsimp only [entries, inp, rName, rDev, pqSendInputsFor] at hls; rw [hload] at hls
    cases hs : st.session with
    | none => simp [hs] at hls
    | some xg =>
      rcases xg with ⟨x, g⟩; simp only [hs, Option.map, Option.some.injEq, Prod.mk.injEq] at hls
      rcases hls with ⟨rfl, rfl⟩; obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
      have hb := reachPqFor_session_clone_bounds hR hsess; have hparts := sessionDataParts_reachPqFor hR hsess
      refine ⟨rfl, fun sd hsd => ?_⟩; injection hsd with hsd'; subst hsd'
      refine ⟨by omega, fun p hp0 => ?_, fun otr hotr => ?_, ?_⟩
      · dsimp only [ProtoSessionData.ofSession, pqSessionOf] at hp0; split_ifs at hp0
        · injection hp0 with hp0'; subst hp0'; dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoPendingPreKeyData.ofModel]; rw [hb.2.2.2.2.2.2.2.2.2.1]; decide
        · cases hp0
      · rw [hlaws.otrExtract_ofSession x g (hsess ▸ reachPqFor_senderChainClamped hR)] at hotr
        have hotr_pqr : otr.pqrState = g₀.session.pqRatchetState :=
          (otrFromSessionState_pqrState hotr).trans (congrArg SessionState.pqRatchetState hsess.symm)
        refine ⟨hb.2.2.2.2.2.2.1, ?_, fun _ => hlaws.otrSendPre_true _ _ _ _,
          fun _ => hlaws.otrSendPre_true _ _ _ _, fun serAddrs sm otr' henc => ?_⟩
        · have : g.session.pqRatchetState.length ≤ 286196 := hb.2.2.2.1; rw [hotr_pqr, hsess]; omega
        · rw [hlaws.otrEncryptEval_eq] at henc; unfold SpqrSendExtDeps.otrEncryptPure SpqrSendExtDeps.otrEncryptPureWith at henc
          rcases hsp : (spqrV1 realCrypto.F realPqxdhPrims.K).send otr.pqrState (coinsTapePad r.toList) with _ | ⟨newPqr, pqKey, pqMsg⟩
          · rw [hsp] at henc; cases henc
          · rw [hsp] at henc; dsimp only at henc; injection henc with hp'; rcases Prod.mk.inj hp' with ⟨hsm_eq, hotr'_eq⟩
            have hnew_le : otr'.pqrState.length ≤ 286196 := by
              rw [← hotr'_eq]; exact topStateTight_length_le _ _ (topStateTight_send _ _ (hotr_pqr ▸ reachPqFor_topStateTight hR) hsp)
            have hser_sd := hlaws.sessSerBounded_of_bounded [] _ (by simp) nofun
              (sessionDataBounded_of_parts (sessionDataParts_applyOtrProto hparts hnew_le))
            refine ⟨by rw [hlaws.otrSessionAfter_apply]; exact hser_sd, hser_sd, fun opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun haddr_le => ?_⟩
            have hsm_le : sm.serialized.length ≤ ptext.length + 512 := by
              rw [← hsm_eq]; exact signalMessage_new_len_le (spqrV1Send_msg_len_le realCrypto.F realPqxdhPrims.K _ _ _ _ _ hsp) haddr_le
            unfold PksmNewBounded optKyberLen; rw [hlaws.unackEval_ofSession hR hsess] at hun
            cases hpp : g.session.pendingPreKey <;> simp only [hpp, Bool.false_eq_true, ↓reduceIte] at hun
            · cases hun
            · simp only [Option.some.injEq, Prod.mk.injEq] at hun; rcases hun with ⟨_, hkpk, _, _, _, hkyb, _⟩
              have hopt_le : (match kpkId, kyberCtOpt with | some id, some bs => 16 + bs.length | _, _ => 0) ≤ 1600 := by
                rw [← hkpk, ← hkyb]; cases hxk : x.kyber with
                | none => simp | some ky => dsimp only [Option.map]; rw [hb.2.2.2.2.2.2.2.2.2.2.2.2.2 ky hxk]; decide
              cases kpkId <;> cases kyberCtOpt <;> dsimp only at hopt_le ⊢ <;> omega
      · intro opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun
        rw [hlaws.unackEval_ofSession hR hsess] at hun
        cases hpp : g.session.pendingPreKey <;> simp only [hpp, Bool.false_eq_true, ↓reduceIte] at hun
        · cases hun
        · simp only [Option.some.injEq, Prod.mk.injEq] at hun; rcases hun with ⟨_, _, htv, hnsec, _, hkyb, _⟩
          rw [← htv, hb.2.2.2.2.2.2.2.2.2.1, ← hnsec]; refine ⟨by decide, by decide, by decide, fun bs hbs => ?_⟩
          rw [← hkyb] at hbs; cases hxk : x.kyber <;> simp only [hxk, Option.map, Option.some.injEq] at hbs
          · cases hbs
          · subst hbs; rw [hb.2.2.2.2.2.2.2.2.2.2.2.2.2 _ hxk]; decide
  refine ⟨hdom_enc, ?_⟩
  dsimp only [evalRes, entries, inp, rName, rDev, lName, lDev, pqSendInputsFor]; unfold ratchetEncEval; rw [hload, hlaws.otrEncryptEval_eq]
  cases hs : st.session with
  | none => exact ⟨nofun, by simp [pqSendModelFor, hs]⟩
  | some xg =>
    rcases xg with ⟨x, g⟩; dsimp only [Option.map]
    obtain ⟨⟨g₀, hR, hp_party, hsess⟩, hg_party, _⟩ := hdom.1 x g hs
    have hb := reachPqFor_session_clone_bounds hR hsess; have inv := reachPqFor_invCli hR
    obtain ⟨remIk0, hrem0⟩ := inv.remoteIdentity_some; rw [hsess] at hrem0
    have hrem_ne : (ProtoSessionData.ofSession (pqSessionOf x g)).remoteIdentityPublic.isEmpty = false := by
      dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem0]; rfl
    have hrem_dec : decodeIdentityKey (ProtoSessionData.ofSession (pqSessionOf x g)).remoteIdentityPublic = .ok remIk0 := by
      dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem0]; exact decodeIdentityKey_serialize remIk0
    rw [hlaws.otrExtract_ofSession x g (hsess ▸ reachPqFor_senderChainClamped hR)]
    rcases hotr : Mut.exec OutgoingTripleRatchet.fromSessionState g.session with ⟨e_otr | otr, taken⟩
    · unfold pqSendModelFor; rw [hs]; dsimp only; unfold SessionState.messageEncrypt; rw [show realPEParams.C = realCrypto from rfl, hotr]; dsimp only
      have he_np : e_otr ≠ .panic := by
        rw [exec_otrFromSessionState] at hotr
        obtain ⟨scOpt, hsc⟩ := eq_self_ex g.session.senderChain; cases scOpt <;> simp only [hsc] at hotr
        · simp only [Prod.mk.injEq, Except.error.injEq] at hotr; rw [← hotr.1]; decide
        · by_cases hv256 : 256 ≤ g.session.version.toNat <;> simp only [hv256, ↓reduceIte] at hotr
          · simp only [Prod.mk.injEq, Except.error.injEq] at hotr; rw [← hotr.1]; decide
          · obtain ⟨riOpt, hri⟩ := eq_self_ex g.session.remoteIdentity; cases riOpt <;> simp only [hri] at hotr
            · simp only [Prod.mk.injEq, Except.error.injEq] at hotr; rw [← hotr.1]; decide
            · cases hotr
      exact ⟨nofun, by cases e_otr <;> first | rfl | exact absurd rfl he_np⟩
    · dsimp only; simp only [hrem_ne, hrem_dec, Bool.false_eq_true, ↓reduceIte, Except.map, hlaws.unackEval_ofSession hR hsess]
      have hotr_facts : ∃ sc, g.session.senderChain = some sc ∧ otr.senderRatchetKey = sc.ratchetKey ∧
          otr.previousCounter = g.session.previousCounter ∧ otr.pqrState = g.session.pqRatchetState ∧
          otr.remoteIdentityKey = remIk0 ∧ otr.localIdentityKey = g.session.localIdentity ∧
          otr.sessionVersion = BitVec.ofNat 8 g.session.version.toNat ∧ taken = { g.session with pqRatchetState := [] } := by
        rw [exec_otrFromSessionState] at hotr
        obtain ⟨scOpt, hsc⟩ := eq_self_ex g.session.senderChain; cases scOpt <;> simp only [hsc] at hotr
        · cases hotr
        · rename_i sc; by_cases hv256 : 256 ≤ g.session.version.toNat <;> simp only [hv256, ↓reduceIte] at hotr
          · cases hotr
          · rw [hrem0] at hotr; injection hotr with h1 h2; injection h1 with h1'; subst h1' h2
            exact ⟨sc, hsc, rfl, rfl, rfl, rfl, rfl, rfl, by rcases g with ⟨_, ⟨_, _, _, _, _, _, _, _, _⟩, _, _⟩; simp_all⟩
      rcases hotr_facts with ⟨sc0, hsc0, _, _, hpqr_eq, _, hloc_otr, hver_otr, htaken⟩
      have h64 : 64 ≤ r.toList.length := by simp [List.Vector.toList_length]
      have hpad_pan : sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
          otr.pqrState (coinsTapePad r.toList) = (pqxdhSpqrSession realPEParams).sendPanics otr.pqrState r.toList := by
        rw [sendPanicsB_eq_sendPanicsPureB]; change sendPanicsPureB _ _ _ _ = sendPanicsPureB _ _ _ _
        unfold sendPanicsPureB; rw [send_fst_coinsTapePad_64 _ _ _ _ h64]; rfl
      have hpad_send : (spqrV1 realCrypto.F realPqxdhPrims.K).send otr.pqrState (coinsTapePad r.toList) =
          (pqxdhSpqrSession realPEParams).send otr.pqrState r.toList := by
        change (toSpqrModel _ _).send _ _ = (toSpqrModel _ _).send _ _; unfold toSpqrModel; dsimp only; rw [send_fst_coinsTapePad_64 _ _ _ _ h64]; rfl
      have haddr_len : ∀ a, (pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party = some a → a.length ≤ 64 := by
        intro a ha; rw [← serializeAddrs_send_for realPEParams aA aB hpair g.party] at ha; unfold serializeProtocolAddresses at ha
        rcases h1 : serviceIdParse uuidTryParse (bytesOfString (addrOfParty aA aB g.party).name) with _ | s <;>
          rcases h2 : serviceIdParse uuidTryParse (bytesOfString (addrOfParty aA aB g.party.other).name) with _ | r <;>
          simp [h1, h2, Option.bind] at ha
        subst ha; simp [addrBytes]
      have hcore (addrs : Option (List (BitVec 8)))
          (haddrs : addrs = g.session.encryptAddresses ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party))
          (haddrs_le : ∀ a, addrs = some a → a.length ≤ 64) (mkCm : SignalMessage → CiphertextMessageVal)
          (hcm_len : ∀ sm, sm.serialized.length ≤ ptext.length + 512 → cmSerializedLen (mkCm sm) ≤ ptext.length + 65536)
          (hwire : ∀ sm, encodeSendWire (mkCm sm) =
            if g.session.pendingPreKey then wirePrekey :: firstMessageBody x g.session sm else wireWhisper :: sm.serialized) :
          let brRes :=
            if (otr.senderChainKey.index == BitVec.allOnes 32 ||
                sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) otr.pqrState (coinsTapePad r.toList)) = true
            then HrmEval.panic
            else match otrEncryptPure realCrypto.F realPqxdhPrims.K otr ptext addrs (coinsTapePad r.toList) with
              | .error _ => .err
              | .ok (sm, otr') => ratchetEncFinish sops entries rName rDev [] [] [] [] (.ofSession (pqSessionOf x g)) (mkCm sm) remIk0 otr'
          (∀ cm c1 c2 c3, brRes = .ok (cm, c1, c2, c3) → cmSerializedLen cm ≤ ptext.length + 65536) ∧
          (match pqSendModelFor realPEParams aA aB st ptext r.toList with
           | none => brRes = .panic | some none => brRes = .err
           | some (some (st', wire)) =>
             ∃ cm remIk x1 g', brRes = .ok (cm, [], [(rName, remIk.publicKey.serialize)],
                 [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => x1) g')]) ∧
               encodeSendWire cm = wire ∧ st' = { st with peerId := some remIk, session := some (x1, g') } ∧
               (encodeRecordUnderExtras (fun _ => x1) g').length ≤ FS_SAFE_MAX_FILESIZE) := by
        intro brRes; dsimp only [brRes]; rw [hpad_pan]
        unfold pqSendModelFor; rw [hs]; dsimp only; unfold SessionState.messageEncrypt; rw [show realPEParams.C = realCrypto from rfl, hotr]; dsimp only
        cases hsp_pan : (pqxdhSpqrSession realPEParams).sendPanics otr.pqrState r.toList with
        | true =>
          simp only [Bool.or_true, ↓reduceIte]; unfold OutgoingTripleRatchet.encrypt; rw [mut_exec_bind]
          have hg_o : Mut.exec (get : Mut (OutgoingTripleRatchet _) _) otr = (.ok otr, otr) := rfl
          rw [hg_o]; dsimp only; rw [hsp_pan]; simp only [↓reduceIte, mut_exec_throw_bind]; exact ⟨nofun, trivial⟩
        | false =>
          have hsome : ((pqxdhSpqrSession realPEParams).send otr.pqrState r.toList).isSome = true := by
            rw [hpqr_eq, ← hsess]; exact reachPqFor_spqr_send_some_or_panic hR h64 (by rw [hsess, ← hpqr_eq]; exact hsp_pan)
          obtain ⟨⟨newPqr, pqrKey, pqrMsg⟩, hsp_ok⟩ := Option.isSome_iff_exists.mp hsome
          cases hidx : (otr.senderChainKey.index == BitVec.allOnes 32) with
          | true =>
            simp only [Bool.true_or, ↓reduceIte]; unfold OutgoingTripleRatchet.encrypt ChainKey.nextChainKey; rw [mut_exec_bind]
            have hg_o : Mut.exec (get : Mut (OutgoingTripleRatchet _) _) otr = (.ok otr, otr) := rfl
            rw [hg_o]; dsimp only; rw [hsp_pan]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hsp_ok]; dsimp only; simp only [eq_of_beq hidx, ↓reduceIte, mut_exec_bind, mut_exec_liftE]; exact ⟨nofun, trivial⟩
          | false =>
            simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            have hpure_eq : otrEncryptPure realCrypto.F realPqxdhPrims.K otr ptext addrs (coinsTapePad r.toList) =
                otrEncryptPure realCrypto.F realPqxdhPrims.K otr ptext addrs r.toList := by unfold otrEncryptPure; rw [hpad_send]; rfl
            rw [hpure_eq]
            have hmod_eq := otrEncryptPure_eq_model (C := realCrypto) (K := realPqxdhPrims.K)
              (spqr := pqxdhSpqrSession realPEParams) (otr := otr) (ptext := ptext)
              (serializedAddrs := addrs) (paddedTape := r.toList) rfl rfl rfl
              (by rw [sendPanicsB_eq_sendPanicsPureB]; exact hsp_pan) (ne_of_beq_false hidx)
            rw [← haddrs, hmod_eq]; unfold otrEncryptPure SpqrSendExtDeps.otrEncryptPure SpqrSendExtDeps.otrEncryptPureWith
            have hsp_v1 : (spqrV1 realCrypto.F realPqxdhPrims.K).send = (pqxdhSpqrSession realPEParams).send := rfl
            rw [hsp_v1, hsp_ok]; dsimp only; rw [hrem0]; dsimp only
            have hsm_len := signalMessage_new_len_le (F := realCrypto.F)
              (ver := otr.sessionVersion) (macK := ((otr.senderChainKey.messageKeys realCrypto.F).generateKeys realCrypto.F pqrKey).macKey)
              (addrs := addrs) (rk := otr.senderRatchetKey.publicKey) (ctr := otr.senderChainKey.index)
              (pctr := otr.previousCounter) (ptext := ptext) (pqMsg := pqrMsg) (sIk := otr.localIdentityKey) (rIk := otr.remoteIdentityKey)
              (k := ((otr.senderChainKey.messageKeys realCrypto.F).generateKeys realCrypto.F pqrKey).cipherKey)
              (iv := ((otr.senderChainKey.messageKeys realCrypto.F).generateKeys realCrypto.F pqrKey).iv)
              (spqrV1Send_msg_len_le realCrypto.F realPqxdhPrims.K _ _ _ _ _ hsp_ok) haddrs_le
            unfold ratchetEncFinish; dsimp only [entries, inp, rName, rDev, pqSendInputsFor]; rw [hpeer]; dsimp only
            set otr' : OutgoingTripleRatchet (List (BitVec 8)) :=
              { otr with senderChainKey := ⟨bytesToKey32 (chainHmac realCrypto.F otr.senderChainKey.key chainKeySeed), otr.senderChainKey.index + 1⟩, pqrState := newPqr }
            set s' := otr'.applyToSessionState taken
            have hme_ok : SessionState.messageEncrypt realCrypto protoSignalCodec (pqxdhSpqrSession realPEParams)
                ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party) ptext r.toList g.session =
                (.ok (SignalMessage.new realCrypto.F protoSignalCodec otr.sessionVersion
                  ((otr.senderChainKey.messageKeys realCrypto.F).generateKeys realCrypto.F pqrKey).macKey addrs
                  otr.senderRatchetKey.publicKey otr.senderChainKey.index otr.previousCounter
                  (aesCbcEncrypt aes256Enc ((otr.senderChainKey.messageKeys realCrypto.F).generateKeys realCrypto.F pqrKey).cipherKey
                    ((otr.senderChainKey.messageKeys realCrypto.F).generateKeys realCrypto.F pqrKey).iv ptext)
                  otr.localIdentityKey otr.remoteIdentityKey pqrMsg), s') := by
              unfold SessionState.messageEncrypt; rw [hotr]; dsimp only; rw [← haddrs, hmod_eq]; unfold SpqrSendExtDeps.otrEncryptPure SpqrSendExtDeps.otrEncryptPureWith; rw [hsp_v1, hsp_ok]
            obtain ⟨_, hR', hsess'⟩ := reachPqFor_of_messageEncrypt hR hp_party hsess hme_ok
            have happly : applyOtrProto otr' (.ofSession (pqSessionOf x g)) = .ofSession (pqSessionOf x { g with session := s' }) := by
              dsimp only [s']; rw [htaken]; exact applyOtrProto_pqSessionOf otr' x g (by simp [hsc0])
            have hrec_le := reachPqFor_encodeRecord_le_1209331_of_eq (g := { g with session := s' }) hR' hsess'
            rcases hpid : st.peerId with _ | known
            · simp only [PqParty.trusts, hpid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [happly, hlaws.sessEnc_curr hR' hsess']; dsimp only [dirUpsert]
              exact ⟨fun cm _ _ _ h => by injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩; exact hcm_len _ hsm_len,
                ⟨_, remIk0, x, _, rfl, hwire _, rfl, by unfold FS_SAFE_MAX_FILESIZE; omega⟩⟩
            · simp only [PqParty.trusts, hpid, identityKey_beq_eq_decide]
              by_cases hkn : known = remIk0
              · simp only [hkn, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                rw [happly, hlaws.sessEnc_curr hR' hsess']; dsimp only [dirUpsert]
                exact ⟨fun cm _ _ _ h => by injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩; exact hcm_len _ hsm_len,
                  ⟨_, remIk0, x, _, rfl, hwire _, rfl, by unfold FS_SAFE_MAX_FILESIZE; omega⟩⟩
              · simp only [hkn, decide_false, Bool.not_false, ↓reduceIte]; exact ⟨nofun, trivial⟩
      by_cases hpend : g.session.pendingPreKey = true
      · simp only [hpend, ↓reduceIte, hb.2.2.2.2.2.2.2.2.2.1, show ((0#64 + 2592000#64 : BitVec 64).slt 0#64) = false by decide, Bool.false_eq_true]
        let kybPay : Option KyberPayload := x.kyber.map fun (k : PendingKyberPreKey) => ⟨k.preKeyId, k.ciphertext⟩
        have hpksm_new (sm : SignalMessage) : pops.pksmBuild otr.sessionVersion (ProtoSessionData.ofSession (pqSessionOf x g)).localRegistrationId
            x.pending.preKeyId x.pending.signedPreKeyId kybPay x.pending.baseKey otr.localIdentityKey sm =
          .ok (PreKeySignalMessage.new (BitVec.ofNat 8 g.session.version.toNat) x.localRegistrationId x.pending.preKeyId x.pending.signedPreKeyId
            kybPay x.pending.baseKey g.session.localIdentity sm) := by rw [hlaws.pksmBuild_eq, hver_otr, hloc_otr]; rfl
        have hpksm_len (sm : SignalMessage) (hsm_le : sm.serialized.length ≤ ptext.length + 512) :
            (PreKeySignalMessage.new (BitVec.ofNat 8 g.session.version.toNat) x.localRegistrationId x.pending.preKeyId x.pending.signedPreKeyId
              kybPay x.pending.baseKey g.session.localIdentity sm).serialized.length ≤ ptext.length + 65536 := by
          unfold PreKeySignalMessage.new ProtoPreKeySignalMessage.encode IdentityKey.serialize; dsimp only; simp only [List.length_cons, List.length_append]
          have hu (t : Nat) (ht : 8 * t < 128) (o : Option (BitVec 32)) : (uint32Field t o).length ≤ 11 := by
            cases o with | none => simp [uint32Field] | some v =>
              unfold uint32Field; rw [List.length_append, prostKey_len_one (by omega), prostVarint_eq_encodeVarint (by have := v.isLt; omega)]
              have := varintAux_len_le 10 (BitVec.ofNat 64 v.toNat); unfold encodeVarint; omega
          have hb33 (t : Nat) (ht : 8 * t + 2 < 128) (pk : PublicKey) : (bytesField t (some pk.serialize)).length ≤ 45 := by
            unfold bytesField; rw [List.length_append, List.length_append, prostKey_len_one ht, show pk.serialize.length = 33 by simp [PublicKey.serialize], prostVarint_len_one (by omega)]; omega
          have hf4 : (bytesField 4 (some sm.serialized)).length ≤ sm.serialized.length + 11 := by
            unfold bytesField; rw [List.length_append, List.length_append, prostKey_len_one (by omega), prostVarint_eq_encodeVarint (by omega)]
            have := varintAux_len_le 10 (BitVec.ofNat 64 sm.serialized.length); unfold encodeVarint; omega
          have hf78 : (uint32Field 7 (kybPay.map (·.preKeyId))).length + (bytesField 8 (kybPay.map (·.ciphertext))).length ≤ 1600 := by
            dsimp only [kybPay]; cases hxk : x.kyber with | none => simp [uint32Field, bytesField] | some ky =>
              dsimp only [Option.map]; have := hu 7 (by omega) (some ky.preKeyId); unfold bytesField
              rw [List.length_append, List.length_append, prostKey_len_one (by omega), hb.2.2.2.2.2.2.2.2.2.2.2.2.2 ky hxk, prostVarint_eq_encodeVarint (by decide), show (encodeVarint (BitVec.ofNat 64 1569)).length = 2 from rfl]; omega
          have hu1 := hu 1 (by omega) x.pending.preKeyId; have hb2 := hb33 2 (by omega) x.pending.baseKey; have hb3 := hb33 3 (by omega) g.session.localIdentity.publicKey
          have hu5 := hu 5 (by omega) (some x.localRegistrationId); have hu6 := hu 6 (by omega) (some x.pending.signedPreKeyId); omega
        have hstep := hcore ((pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party) (by unfold SessionState.encryptAddresses; simp [hpend]) haddr_len
          (fun sm => .preKey (PreKeySignalMessage.new (BitVec.ofNat 8 g.session.version.toNat) x.localRegistrationId x.pending.preKeyId x.pending.signedPreKeyId kybPay x.pending.baseKey g.session.localIdentity sm) sm.addresses)
          hpksm_len (fun sm => by simp [hpend]; rfl)
        dsimp only [entries, inp, rName, rDev, lName, lDev, pqSendInputsFor] at hstep
        rw [serializeAddrs_send_for realPEParams aA aB hpair st.party, show (pqxdhSessionParamsFor realPEParams aA aB).sendAddrs st.party = (pqxdhSessionParamsFor realPEParams aA aB).sendAddrs g.party by rw [hg_party]]
        cases hcond : (otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) otr.pqrState (coinsTapePad r.toList)) with
        | true => simp only [hcond, ↓reduceIte] at hstep ⊢; exact hstep
        | false =>
          simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
          unfold otrEncryptPure at hstep
          unfold SpqrSendExtDeps.otrEncryptPure SpqrSendExtDeps.otrEncryptPureWith
          cases hsp : (spqrV1 realCrypto.F realPqxdhPrims.K).send otr.pqrState (coinsTapePad r.toList) with
          | none => simp only [hsp] at hstep ⊢; exact hstep
          | some res =>
            rcases res with ⟨_, _, _⟩; simp only [hsp] at hstep ⊢; dsimp only [kybPay] at hpksm_new hstep ⊢
            cases hxk : x.kyber <;> (simp only [hxk, Option.map] at hpksm_new hstep ⊢; rw [hpksm_new]; exact hstep)
      · simp only [Bool.eq_false_iff.mpr hpend, Bool.false_eq_true, ↓reduceIte]
        have hstep := hcore none (by unfold SessionState.encryptAddresses; simp [hpend]) nofun (fun sm => .signal sm sm.addresses)
          (fun sm hle => by dsimp only [cmSerializedLen]; omega) (fun sm => by simp [hpend]; rfl)
        dsimp only [entries, inp, rName, rDev, lName, lDev, pqSendInputsFor] at hstep
        exact hstep

private theorem ratchetDecSignal_bridge_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {body : List (BitVec 8)} {sm : SignalMessage} (rc : BitVec 256)
    (hbody : body.length ≤ stdinCapBytes) (htf : SignalMessage.tryFrom protoSignalCodec body = .ok sm) :
    let inp := pqRecvInputsFor realPEParams aA aB st (wireWhisper :: body) rc
    let entries := (initFsState (cliProcessInputs inp)).entries
    let rName := bytesOfString (addrOfParty aA aB st.party.other).name
    let rDev := BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device
    let lName := bytesOfString (addrOfParty aA aB st.party).name
    let lDev := BitVec.ofNat 8 (addrOfParty aA aB st.party).device
    let evalRes := ratchetDecSignalEval realCrypto.F realPqxdhPrims.K pops sops entries sm rName rDev lName lDev [] [] [] (keyToBytes32 rc)
    ratchetDecSignalDom realCrypto.F realPqxdhPrims.K pops sops entries sm rName rDev lName lDev [] [] [] (keyToBytes32 rc) ∧
    (match pqRecvWhisperModelFor realPEParams aA aB st body rc with
     | none => evalRes = .panic | some none => evalRes = .err
     | some (some (st', pt)) =>
       ∃ remIk x g', evalRes = .ok (pt, [], [(rName, remIk.publicKey.serialize)],
           [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => x) g')]) ∧
         st' = { st with peerId := some remIk, session := some (x, g') } ∧
         (encodeRecordUnderExtras (fun _ => x) g').length ≤ FS_SAFE_MAX_FILESIZE) := by
  intro inp entries rName rDev lName lDev evalRes
  obtain ⟨hser, hser9, hct_le, hpq_le⟩ := signalMessage_tryFrom_bounds htf; have hcap_val : stdinCapBytes = 1048576 := rfl
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st)
    (cmd := .recv (addrOfParty aA aB st.party.other)) (coins := keyToBytes32 rc) (stdin := wireWhisper :: body) hpair nil_dirs_bundle bundleFlat_nil
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom
    (cmd := .recv (addrOfParty aA aB st.party.other)) (coins := keyToBytes32 rc) (stdin := wireWhisper :: body) nil_dirs_bundle bundleFlat_nil
  have hpeer := (storesEval_pqInputsFor hpair hdom
    (cmd := .recv (addrOfParty aA aB st.party.other)) (coins := keyToBytes32 rc) (stdin := wireWhisper :: body) nil_dirs_bundle bundleFlat_nil).2.2.2.1
  have hp_len (Q : Party) : (bytesOfString (addrOfParty aA aB Q).name).length ≤ 8180 := by
    rw [bytesOfString_validCliName_length (validCliAddress_of_pair hpair Q)]; decide
  have hdom_dec : ratchetDecSignalDom realCrypto.F realPqxdhPrims.K pops sops entries sm rName rDev lName lDev [] [] [] (keyToBytes32 rc) := by
    refine ⟨hp_len _, hp_len _,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair _),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair _),
      by omega, by rw [hser]; omega, by omega, by unfold MAX_MALLOC_REQ; omega, by rw [hser]; omega,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 (addrOfParty aA aB st.party.other) (validCliAddress_of_pair hpair st.party.other) [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 (addrOfParty aA aB st.party.other) (validCliAddress_of_pair hpair st.party.other) [] nofun,
      by decide, by decide, fun bs hg hne => by
        dsimp only [entries, inp, rName, rDev, pqRecvInputsFor] at hg
        exact sessDeserBounded_pqInputsFor (cmd := .recv (addrOfParty aA aB st.party.other))
          (coins := keyToBytes32 rc) (stdin := wireWhisper :: body) hlaws hpair hdom nil_dirs_bundle bundleFlat_nil hg hne, ?_⟩
    intro prev curr hls; dsimp only [entries, inp, rName, rDev, pqRecvInputsFor] at hls; rw [hload] at hls
    cases hs : st.session with
    | none => simp [hs] at hls
    | some xg =>
      rcases xg with ⟨x, g⟩; simp only [hs, Option.map, Option.some.injEq, Prod.mk.injEq] at hls
      rcases hls with ⟨rfl, rfl⟩; obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
      have hb := reachPqFor_session_clone_bounds hR hsess; have inv := reachPqFor_invCli hR
      have htr_seed : ∀ selfS tr, pops.trExtract (.ofSession (pqSessionOf x g)) selfS = .ok tr →
          RcsSeedInv tr.ratchet.receiverChains ∧ TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState := fun selfS tr htr => by
        obtain ⟨_, hpqr_tr, hrcs_tr, _⟩ := hlaws.trExtract_ok x g selfS tr htr
        exact ⟨⟨hrcs_tr ▸ hsess ▸ inv.receiverChains_len, fun rc_c hrc_c => by
          rw [hrcs_tr, ← hsess] at hrc_c; exact ⟨(inv.receiverChains_inv rc_c hrc_c).2.2.1, (inv.receiverChains_inv rc_c hrc_c).2.2.2⟩⟩,
          hpqr_tr ▸ hsess ▸ reachPqFor_topStateTight hR⟩
      refine ⟨rfl, fun sd hsd => ?_⟩; injection hsd with hsd'; subst hsd'
      refine ⟨hb.1, hb.2.1, hb.2.2.1, hlaws.tryDecryptPred_true _ _ _ _ _ _ _ _, hlaws.allow_set_session_state,
        fun pt sd'' rik hev => hlaws.sessSerBounded_of_bounded [] sd'' (by simp) nofun
          (sessionDataBounded_of_parts (sessionDataParts_ratTryDecrypt (sessionDataParts_reachPqFor hR hsess) htr_seed hlaws.consumeMkEval_eq hev hlaws.dhRatchetEvict_eq hlaws.commitSpqrState_eq)),
        fun selfS tr htr => ?_⟩
      obtain ⟨hrem_tr, hpqr_tr, hrcs_tr, hmfj⟩ := hlaws.trExtract_ok x g selfS tr htr
      have _ : tr.ratchet.receiverChains.length ≤ 5 := hrcs_tr ▸ hsess ▸ inv.receiverChains_len
      have hok_tr : CryptoVerification.SessionModel.ChainsOk tr.ratchet := chainsOk_of_rcsSeedInv (htr_seed selfS tr htr).1
      refine ⟨hb.2.2.2.2.2.2.1, by dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem_tr]; exact decodeIdentityKey_serialize _,
        ⟨g.session.receiverChains, rfl⟩, hok_tr,
        fun hself => hmfj (by
          rw [hself]; unfold ratchetIsSelfSend
          cases decodeIdentityKey (ProtoSessionData.ofSession (pqSessionOf x g)).localIdentityPublic
          · rfl
          · split_ifs
            · rfl
            · cases decodeIdentityKey (ProtoSessionData.ofSession (pqSessionOf x g)).remoteIdentityPublic
              · rfl
              · exact isSameAccountBool_validPair hpair st.party _ _),
        fun rs1 ck hst => (chainsOk_of_ratEvalDhRatchetStep hok_tr hst hlaws.dhRatchetEvict_eq).2,
        by have h286 : g.session.pqRatchetState.length ≤ 286196 := hb.2.2.2.1; rw [hpqr_tr]; omega,
        hlaws.trPqrValid_topStateTight _ (htr_seed selfS tr htr).2, by omega,
        fun rc_ch hrc_ch mkg hmkg => by rw [hrcs_tr, ← hsess] at hrc_ch; have := (inv.receiverChains_inv rc_ch hrc_ch).2.2.2 mkg hmkg; omega,
        fun _ => by simp [keyToBytes32], Or.inl hlaws.allow_excuse, hlaws.allow_verify_mac,
        hlaws.allow_alloc_format, hlaws.allow_consume_mk,
        fun _ _ _ => hlaws.consumeMkDom_true _ _ _ _ _,
        fun _ _ _ _ _ => hlaws.consumeMkDom_true _ _ _ _ _⟩
  refine ⟨hdom_dec, ?_⟩
  dsimp only [evalRes, entries, inp, rName, rDev, lName, lDev, pqRecvInputsFor]; unfold ratchetDecSignalEval pqRecvWhisperModelFor; rw [hload, htf]
  cases hs : st.session with
  | none => rfl
  | some xg =>
    rcases xg with ⟨x, g⟩; dsimp only [Option.map]
    obtain ⟨⟨g₀, hR, hp_party, hsess⟩, hg_party, _⟩ := hdom.1 x g hs
    have inv := reachPqFor_invCli hR; obtain ⟨remIk0, hrem0⟩ := inv.remoteIdentity_some; rw [hsess] at hrem0
    unfold pqxdhSessionDecryptModelFor
    have hsv_eq : g.session.sessionVersion = 4#32 := hsess ▸ inv.sessionVersion_eq
    have hsd_sv : (ProtoSessionData.ofSession (pqSessionOf x g)).sessionVersion = g.session.sessionVersion := rfl; rw [hsd_sv]
    by_cases hver : (if g.session.sessionVersion == 0#32 then 2#32 else g.session.sessionVersion) = sm.messageVersion.zeroExtend 32
    · have hbne_f : ((if (g.session.sessionVersion == 0#32) = true then 2#32 else g.session.sessionVersion) != sm.messageVersion.zeroExtend 32) = false := by rw [bne_eq_false_iff_eq]; exact hver
      simp only [hbne_f, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨htd1, htd2⟩ := evalTryDecrypt_eq_tryDecryptFromRecord_for hlaws hpair x g (hsess ▸ reachPqFor_senderChainClamped hR) hrem0 sm .whisper rc hver
      have htd_w := htd2 rfl; rw [hg_party] at htd_w; rw [htd_w, show realPEParams.C = realCrypto from rfl]
      obtain ⟨⟨e_td | pt, s'⟩, hmod⟩ := eq_self_ex (SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams) ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) sm .whisper rc g.session)
      · rw [hmod] at htd1 ⊢; cases e_td <;> (dsimp only at htd1 ⊢; rw [hg_party] at htd1; rw [htd1])
      · rw [hmod] at htd1 ⊢; dsimp only at htd1 ⊢; rw [hg_party] at htd1; rw [htd1]; dsimp only
        have hs'_rem : s'.remoteIdentity = some remIk0 := by
          unfold SessionState.tryDecryptFromRecord SessionState.tryDecryptWithState at hmod
          split_ifs at hmod
          · cases hmod
          · rcases htr0 : Mut.exec TripleRatchet.fromSessionState g.session with ⟨_ | tr, s_tk⟩
            · simp [mut_exec_bind, htr0] at hmod
            · simp only [mut_exec_bind, htr0] at hmod
              obtain ⟨⟨_ | _, _⟩, hdecP⟩ := eq_self_ex (Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams)
                ((pqxdhSessionParamsFor realPEParams aA aB).expectedAddrs g.party) sm .whisper rc) tr)
              · rw [hdecP] at hmod; simp [mut_exec_liftE] at hmod
              · rw [hdecP] at hmod; simp only [mut_exec_liftE] at hmod; injection hmod with _ hs_eq
                rw [exec_trFromSessionState, hrem0] at htr0; injection htr0 with _ hst; rw [← hs_eq, ← hst]; rfl
        rw [hs'_rem]; dsimp only [entries, inp, rName, rDev, pqRecvInputsFor]; rw [hpeer]; dsimp only
        obtain ⟨_, hR', hsess'⟩ := reachPqFor_of_tryDecrypt hR hp_party hsess htf hmod
        have hrec_le := reachPqFor_encodeRecord_le_1209331_of_eq (g := { g with session := s' }) hR' hsess'
        rcases hpid : st.peerId with _ | known
        · simp only [PqParty.trusts, hpid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hlaws.sessEnc_curr (g := { party := st.party, session := s', epoch := g.epoch, chainEpochs := g.chainEpochs }) hR' hsess']; dsimp only [dirUpsert]
          exact ⟨remIk0, x, { party := st.party, session := s', epoch := g.epoch, chainEpochs := g.chainEpochs },
            rfl, by simp [hg_party], by dsimp only [encodeRecordUnderExtras] at hrec_le ⊢; unfold FS_SAFE_MAX_FILESIZE; omega⟩
        · simp only [PqParty.trusts, hpid, identityKey_beq_eq_decide]
          by_cases hkn : known = remIk0
          · simp only [hkn, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [hlaws.sessEnc_curr (g := { party := st.party, session := s', epoch := g.epoch, chainEpochs := g.chainEpochs }) hR' hsess']; dsimp only [dirUpsert]
            exact ⟨remIk0, x, { party := st.party, session := s', epoch := g.epoch, chainEpochs := g.chainEpochs },
              rfl, by simp [hg_party], by dsimp only [encodeRecordUnderExtras] at hrec_le ⊢; unfold FS_SAFE_MAX_FILESIZE; omega⟩
          · simp [hkn]
    · have hbne_t : ((if (g.session.sessionVersion == 0#32) = true then 2#32 else g.session.sessionVersion) != sm.messageVersion.zeroExtend 32) = true := by rw [bne_iff_ne]; exact hver
      simp only [hbne_t, ↓reduceIte]
      have hver_ne : g.session.version.toNat ≠ sm.messageVersion.toNat := by
        intro heq; apply hver; unfold SessionState.version at heq; rw [hsv_eq] at heq ⊢
        simp only [↓reduceIte, show ¬ ((4#32 : BitVec 32) = 0) by decide] at heq ⊢
        exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := sm.messageVersion.isLt; omega)]; exact heq)
      unfold SessionState.tryDecryptFromRecord; simp [hver_ne]

/-! ## 3. Handshake Initiate & Pre-Key Decrypt Bridges -/

private theorem ofU8_toU8 (bs : List (BitVec 8)) : ofU8 (toU8 bs) = bs := by simp [ofU8, toU8, List.map_map, Function.comp_def]
private theorem u8Vec_toU8 (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) : u8Vec n (toU8 bs) = ⟨bs, h⟩ := Subtype.ext (by simp [u8Vec, fitVec, h])
private theorem u8Vec_vecU8 {n : Nat} (v : List.Vector (BitVec 8) n) : u8Vec n (vecU8 v) = v := by rcases v with ⟨bs, h⟩; exact u8Vec_toU8 bs n h
private theorem toU8_bne_zero32 (bs : List (BitVec 8)) : (toU8 bs != List.replicate 32 (0 : UInt8)) = !(bs == List.replicate 32 0#8) := by
  rw [show List.replicate 32 (0 : UInt8) = toU8 (List.replicate 32 0#8) from rfl]
  by_cases heq : bs = List.replicate 32 0#8
  · subst heq; simp
  · have hne : toU8 bs ≠ toU8 (List.replicate 32 0#8) := fun h => heq (by rw [← ofU8_toU8 bs, h, ofU8_toU8])
    rw [bne_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr heq]; rfl
private theorem hkdfDerive96_lengths (X : UnreachedPqxdhPrimitives) (s : SignalPqxdh.Bytes) :
    let dk := (modelPrims X realPEParams).hkdfDerive96 s
    (ofU8 dk.rootKey).length = 32 ∧ (ofU8 dk.chainKey).length = 32 ∧ (ofU8 dk.pqrKey).length = 32 := by
  dsimp only [modelPrims, SignalPqxdh.hkdfDerive96Ref, SignalPqxdh.hkdfExpand96Ref, SignalPqxdh.hmacSha256Ref, SignalPqxdh.sha256Ref]
  simp [SignalPqxdh.fitBytesRef_length]
private theorem clampScalarBytes_eq_ratchet (sk : List.Vector (BitVec 8) 32) :
    clampScalarBytes sk.toList = (clampScalar sk).toList := by
  rcases sk with ⟨s, hs⟩
  rcases s with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hs; done)
  rfl
private theorem curveKeyPairDecode_keyPairOf (sk : List.Vector (BitVec 8) 32) :
    curveKeyPairDecode (djbKey (keyPairOf realCrypto sk).publicKey.bytes) sk.toList = .ok (keyPairOf realCrypto sk) := by
  unfold curveKeyPairDecode; rw [deserialize_djbKey]; simp only [sk.toList_length, ↓reduceDIte, Except.ok.injEq]
  unfold keyPairOf; dsimp only; congr 2; exact Subtype.ext (clampScalarBytes_eq_ratchet sk)
private theorem kemKeyPairOpt_kyberKey (pub : List.Vector (BitVec 8) 1568) (sec : List.Vector (BitVec 8) 3168) :
    kemKeyPairOpt (kyberKey pub) (0x08#8 :: sec.toList) = some (pub.toList, sec.toList) := by
  unfold kemKeyPairOpt kyberKey; simp [pub.toList_length, sec.toList_length]
private theorem coinsDraw_eq_take_of_le (tape : List (BitVec 8)) (len : Nat) (hle : len ≤ tape.length) :
    (coinsDraw tape len).1 = tape.take len := by
  unfold coinsDraw; dsimp only; rw [Nat.min_eq_right hle, Nat.sub_self, List.replicate_zero, List.append_nil]
private theorem initKemCoins_eq_initiateKemCoins (t : List.Vector (BitVec 8) initiateTapeLen) :
    initKemCoins (t.toList.drop 32) = (initiateKemCoins t).toList := by
  have ht_len : t.toList.length = 192 := t.toList_length
  unfold initiateKemCoins; rw [List.Vector.toList_ofFn]
  apply List.ext_getElem
  · simp [initKemCoins]
  · intro i hi1 _; have hi32 : i < 32 := by simpa [initKemCoins] using hi1
    dsimp only [initKemCoins] at hi1 ⊢; simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [coinsDraw_eq_take_of_le _ 4 (by simp [List.length_drop, ht_len]; omega), List.drop_drop]
    have hlt : 32 + 4 * i < t.toList.length := by omega
    rcases hd : t.toList.drop (32 + 4 * i) with _ | ⟨b, _⟩
    · have : 0 < (t.toList.drop (32 + 4 * i)).length := by simp [List.length_drop, ht_len]; omega
      rw [hd] at this; simp at this
    · have h0 : (t.toList.drop (32 + 4 * i))[0]? = some b := by simp [hd]
      rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hlt] at h0
      injection h0 with hb; subst hb; simp [List.Vector.get_eq_get_toList, List.get_eq_getElem]
private theorem spqrInitialStateRes_a2b_false (pqrKey : List (BitVec 8)) (h32 : pqrKey.length = 32) :
    spqrInitialStateRes realCrypto.F realPqxdhPrims.K (initSpqrParams pqrKey false) =
      .ok ((pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 pqrKey)) := by
  have hpar : initSpqrParams pqrKey false = libsignalSpqrParams false .a2b (bytesToKey32 pqrKey) := by
    unfold initSpqrParams libsignalSpqrParams libsignalChainParams Direction.ofSpqrDirection; simp [keyToBytes32_bytesToKey32 h32]
  rw [hpar]; unfold spqrInitialStateRes
  obtain ⟨st, hok, heq, _⟩ := spqrV1Init_eq realCrypto.F realPqxdhPrims.K .a2b (bytesToKey32 pqrKey)
  rw [hok]; change Except.ok st = Except.ok (spqrV1Init realCrypto.F realPqxdhPrims.K .a2b (bytesToKey32 pqrKey)); rw [heq]
private def dummyUnreachedPrims : UnreachedPqxdhPrimitives where
  sigPkGen := fun _ => []; sigSign := fun _ _ _ => []; scalarMul := fun _ _ => []
  scalarAdd := fun _ _ => []; kemKeyGen := fun _ => ([], []); pow8 := fun _ => []; isValidDhTriple := fun _ _ _ => false

private theorem readBundleData?_bounds {entries : FsPath → Option FsEntry} {dir : List (BitVec 8)}
    {rDev : BitVec 8} {bd : PreKeyBundleData} (hrd : readBundleData? entries dir rDev = some bd) :
    bd.signedPreKeySig.length < 2 ^ 61 ∧ bd.kyberPreKeySig.length < 2 ^ 61 ∧ bd.kyberPreKeyPublicRaw.length = 1568 := by
  unfold readBundleData? at hrd; dsimp only [bind] at hrd; simp only [Option.bind_eq_some_iff] at hrd
  rcases hrd with ⟨_, _, _, _, _, _, _, _, spkF, _, ⟨_, _, spkSig⟩, hspk, kpkF, _, ⟨_, kpkKeyRaw, kpkSig⟩, hkpk, opkF, _, hopk_rest⟩
  have hsig_len {f : List (BitVec 8)} {i : BitVec 32} {kr sg : List (BitVec 8)} (hs : splitSigned f = some (i, kr, sg)) : sg.length < 2 ^ 61 := by
    unfold splitSigned at hs; rcases hsi : splitId f with _ | ⟨_, rest⟩ <;> rw [hsi] at hs
    · cases hs
    · dsimp only at hs; split_ifs at hs; injection hs with h'; rcases Prod.mk.inj (Prod.mk.inj h').2 with ⟨_, rfl⟩; rw [List.length_drop]; omega
  have hkpk_raw {kr raw : List (BitVec 8)} (hk : (kemPublicKeyDecode kr).toOption = some raw) : raw.length = 1568 := by
    unfold kemPublicKeyDecode at hk; rcases kr with _ | ⟨b, rest⟩
    · simp [Except.toOption] at hk
    · by_cases hb : b = 8#8 <;> by_cases hl : rest.length = 1568 <;> simp [hb, hl, Except.toOption] at hk; subst hk; exact hl
  cases he : opkF.isEmpty with
  | true =>
    rw [he] at hopk_rest; dsimp only [bind] at hopk_rest; simp only [↓reduceIte, Option.bind_some, Option.bind_eq_some_iff] at hopk_rest
    rcases hopk_rest with ⟨_, _, _, hk_dec, hbd⟩; injection hbd with hbd'; subst hbd'; exact ⟨hsig_len hspk, hsig_len hkpk, hkpk_raw hk_dec⟩
  | false =>
    rw [he] at hopk_rest; dsimp only [bind] at hopk_rest; simp only [Bool.false_eq_true, ↓reduceIte] at hopk_rest
    rcases hsp : splitId opkF with _ | ⟨_, _⟩
    · simp [hsp, Option.bind] at hopk_rest
    · simp only [hsp, Option.bind_some, Option.bind_eq_some_iff] at hopk_rest
      rcases hopk_rest with ⟨_, _, _, _, _, hk_dec, hbd⟩; injection hbd with hbd'; subst hbd'; exact ⟨hsig_len hspk, hsig_len hkpk, hkpk_raw hk_dec⟩

private theorem handshakeInitDom_of_readBundleData?_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st) (hs_none : st.session = none)
    {extra : List (String × List (BitVec 8))} (hextra_f : BundleFilesFlatRaw extra)
    (t : List.Vector (BitVec 8) initiateTapeLen) {bd : PreKeyBundleData}
    (hrd : readBundleData?
      (initFsState (cliProcessInputs (pqInputsFor realPEParams aA aB st
        (.init (addrOfParty aA aB st.party.other) bundleDir) extra t.toList []))).entries
      (bytesOfString bundleDir) (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device) = some bd) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let inp := pqInputsFor realPEParams aA aB st (.init peerAddr bundleDir) extra t.toList []
    handshakeInitDom realCrypto.F realPqxdhPrims.K pops sops (initFsState (cliProcessInputs inp)).entries
      (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)
      (bytesOfString myAddr.name) (BitVec.ofNat 8 myAddr.device) [] [] [] bd t.toList := by
  intro peerAddr myAddr inp
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st)
    (cmd := .init peerAddr bundleDir) (coins := t.toList) (stdin := []) hpair (by simp) hextra_f
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom
    (cmd := .init peerAddr bundleDir) (coins := t.toList) (stdin := []) (by simp) hextra_f
  have hp_len (Q : Party) : (bytesOfString (addrOfParty aA aB Q).name).length ≤ 8180 := by
    rw [bytesOfString_validCliName_length (validCliAddress_of_pair hpair Q)]; decide
  have hbd_bounds := readBundleData?_bounds hrd
  unfold handshakeInitDom
  refine ⟨hp_len _, hp_len _, hbd_bounds.1, hbd_bounds.2.1, hbd_bounds.2.2,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.1 [] nofun, ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.1 [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 peerAddr (validCliAddress_of_pair hpair st.party.other) [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 peerAddr (validCliAddress_of_pair hpair st.party.other) [] nofun,
    by decide, by decide,
    fun bs hg hne => sessDeserBounded_pqInputsFor hlaws hpair hdom (cmd := .init peerAddr bundleDir) (coins := t.toList) (stdin := []) (by simp) hextra_f hg hne,
    (fun prev curr hls => by dsimp only [inp] at hls; rw [hload, hs_none] at hls; cases hls), ?_, Or.inl hlaws.allow_excuse, hlaws.allow_alloc_format, hlaws.allow_set_unack⟩
  intro prev curr ourIk ourIdSk dh4Opt sendRk sendCk pqState localRegId hls _ _ baseKp tape1
  rcases hls with hls | ⟨_, rfl, rfl⟩
  · dsimp only [inp] at hls; rw [hload, hs_none] at hls; cases hls
  · have hic : (initKemCoins tape1).length = 32 := by simp [initKemCoins]
    obtain ⟨kemOut, hkem_out⟩ := eq_self_ex (realPqxdhPrims.encaps ⟨bd.kyberPreKeyPublicRaw, hbd_bounds.2.2⟩ ⟨initKemCoins tape1, hic⟩)
    have hkem_eq : pops.kyberEncaps bd.kyberPreKeyPublicRaw (initKemCoins tape1) = (kemOut.1.toList, kemOut.2.toList) := by
      rw [hlaws.kyberEncaps_eq bd.kyberPreKeyPublicRaw (initKemCoins tape1) hbd_bounds.2.2 hic, hkem_out]
    simp only [hkem_eq, hlaws.deriveKeys_eq dummyUnreachedPrims, hlaws.promotePrev_nil_none]
    set secrets := toU8 (initBuildSecrets (x25519Ref ourIdSk.bytes bd.signedPreKeyPublic.bytes).toList
      (x25519Ref baseKp.privateKey.bytes bd.identityKey.publicKey.bytes).toList
      (x25519Ref baseKp.privateKey.bytes bd.signedPreKeyPublic.bytes).toList dh4Opt kemOut.2.toList)
    set dk := (modelPrims dummyUnreachedPrims realPEParams).hkdfDerive96 secrets
    obtain ⟨hrk32, _, hpqr32⟩ := hkdfDerive96_lengths dummyUnreachedPrims secrets
    intro hcc hspqr
    have hcc_cli := hlaws.createChainEval_eq (bytesToKey32 (ofU8 dk.rootKey)) bd.signedPreKeyPublic
      (initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1 (coinsDraw_fst_length (tape1.drop 128) 32)).privateKey
    rw [keyToBytes32_bytesToKey32 hrk32] at hcc_cli; rw [hcc_cli] at hcc
    have hsendRk32 : sendRk.length = 32 := by
      obtain ⟨ccRes, hcc_res⟩ := eq_self_ex (rootCreateChain realCrypto (bytesToKey32 (ofU8 dk.rootKey))
        bd.signedPreKeyPublic (initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1 (coinsDraw_fst_length (tape1.drop 128) 32)).privateKey)
      rw [hcc_res] at hcc; rcases ccRes with _ | ⟨rk', _⟩ <;> simp [Except.map] at hcc; rcases hcc with ⟨rfl, _⟩; simp [keyToBytes32]
    rw [isSameAccountBool_validPair hpair st.party ourIk bd.identityKey, spqrInitialStateRes_a2b_false _ hpqr32] at hspqr
    injection hspqr with hpq_eq; subst hpq_eq
    exact hlaws.sessSerBounded_of_bounded [] _ (by simp) nofun
      (sessionDataBounded_initBuildSessionState _ _ _ _ _ _ _ _ _ _ hsendRk32
        (topStateTight_length_le _ _ (topStateTight_init realCrypto.F realPqxdhPrims.K .a2b _)) kemOut.1.toList_length)

private noncomputable def initAfterDh4 (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (rName : List (BitVec 8)) (rDev : BitVec 8) (b : PreKeyBundleFields)
    (opkId : Option (BitVec 32)) (opkPub : Option PublicKey) (tape1 : List (BitVec 8)) (ourIk : IdentityKey)
    (baseKp : KeyPair) (selfSession : Bool) (dh1 dh2 dh3 : List (BitVec 8)) (dh4Opt : Option (List (BitVec 8))) :
    HrmEval (DirChanges × DirChanges × DirChanges) :=
  let bundle : PreKeyBundleData := { bundleDataOfFields b rDev with preKeyId := opkId, preKeyPublic := opkPub }
  if bundle.kyberPreKeyPublicRaw.length != 1568 then .err else
    let (ctBs, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
    let (rk, ck, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs)
    let tape2 := tape1.drop 128
    let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
    match pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey with
    | .error _ => .err
    | .ok (sendRk, sendCk) =>
      match spqrInitialStateRes realCrypto.F realPqxdhPrims.K (initSpqrParams pqrKey selfSession) with
      | .error _ => .err
      | .ok pqState =>
        match evalGetLocalRegId entries [] with
        | none => .err
        | some localRegId =>
          let newSd := initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId
          match sops.sessEnc (pops.promotePrev [] none) (some newSd) with
          | none => .err
          | some serBs => .ok ([], dirUpsert [] rName bundle.identityKey.publicKey.serialize, dirUpsert [] (addressTextBytes rName rDev) serBs)

private theorem handshakeInitiate_bridge_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (X : UnreachedPqxdhPrimitives)
    {aA aB : Address} (hpair : ValidAddressPair aA aB) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st) (hs_none : st.session = none)
    {extra : List (String × List (BitVec 8))} (hextra_f : BundleFilesFlatRaw extra)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let inp := pqInputsFor realPEParams aA aB st (.init peerAddr bundleDir) extra t.toList []
    let rName := bytesOfString peerAddr.name
    let rDev := BitVec.ofNat 8 peerAddr.device
    let evalRes := handshakeInitEval realCrypto.F realPqxdhPrims.K pops sops
      (initFsState (cliProcessInputs inp)).entries rName rDev
      (bytesOfString myAddr.name) (BitVec.ofNat 8 myAddr.device) [] [] [] (bundleDataOfFields b rDev) t.toList
    match pqInitModelFor X realPEParams st b t with
    | none => evalRes = .panic
    | some none => evalRes = .err
    | some (some (st', out)) =>
      out = [] ∧
      ∃ x g,
        evalRes = .ok ([], [(rName, (⟨⟨b.idPub⟩⟩ : IdentityKey).publicKey.serialize)],
          [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => x) g)]) ∧
        st' = { st with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, g) } ∧
        (encodeRecordUnderExtras (fun _ => x) g).length ≤ FS_SAFE_MAX_FILESIZE := by
  intro peerAddr myAddr inp rName rDev evalRes
  have hst_ev := storesEval_pqInputsFor hpair hdom (cmd := .init peerAddr bundleDir) (coins := t.toList) (stdin := []) (by simp) hextra_f
  dsimp only [peerAddr] at hst_ev
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom (cmd := .init peerAddr bundleDir) (coins := t.toList) (stdin := []) (by simp) hextra_f
  have hev : handshakeInitEval realCrypto.F realPqxdhPrims.K pops sops
      (initFsState (cliProcessInputs inp)).entries rName rDev
      (bytesOfString myAddr.name) (BitVec.ofNat 8 myAddr.device) [] [] [] (bundleDataOfFields b rDev) t.toList = evalRes := rfl
  clear_value evalRes
  dsimp only [inp, rName, rDev, peerAddr, myAddr] at hev; unfold handshakeInitEval at hev; unfold pqInitModelFor CryptoVerification.SignalSession.pqInitModel
  rw [hst_ev.2.2.2.1] at hev; dsimp only [bundleDataOfFields] at hev
  cases htr : st.trusts ⟨⟨b.idPub⟩⟩ with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    rw [ite_eq_left_iff.mpr fun h => absurd (by
      rcases hp : st.peerId with _ | kn
      · simp [PqParty.trusts, hp] at htr
      · simpa [PqParty.trusts, hp, identityKey_beq_eq_decide] using htr) h] at hev
    exact hev.symm
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right_iff.mpr fun h => absurd h (by
      rcases hp : st.peerId with _ | kn
      · simp
      · simpa [PqParty.trusts, hp, identityKey_beq_eq_decide] using htr)] at hev
    unfold initiateState SignalPqxdh.Model.initiateKeys initiateInput
    rw [show realPEParams.C = realCrypto from rfl]; dsimp only [bind, Option.bind, pure, guard]
    have hspk_sv := hlaws.sigVerify_eq X ⟨b.idPub⟩ (PublicKey.serialize ⟨b.spkPub⟩) b.spkSig.toList (by simp [PublicKey.serialize])
    have hkpk_sv := hlaws.sigVerify_eq X ⟨b.idPub⟩ (8#8 :: b.kpkPub.toList) b.kpkSig.toList (by simp)
    simp only [↓reduceIte, hspk_sv, hkpk_sv] at hev ⊢
    rw [show toU8 b.idPub.toList = vecU8 b.idPub from rfl, show toU8 b.spkSig.toList = vecU8 b.spkSig from rfl,
        show toU8 b.kpkSig.toList = vecU8 b.kpkSig from rfl,
        show toU8 (PublicKey.serialize ⟨b.spkPub⟩) = SignalPqxdh.encodeEC (vecU8 b.spkPub) from rfl,
        show toU8 (8#8 :: b.kpkPub.toList) = SignalPqxdh.encodeKEM (vecU8 b.kpkPub) from rfl] at hev
    cases hsv1 : (modelPrims X realPEParams).sigVerify (vecU8 b.idPub) (SignalPqxdh.encodeEC (vecU8 b.spkPub)) (vecU8 b.spkSig) with
    | false => simp [hsv1] at hev; exact hev.symm
    | true =>
      simp only [hsv1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hev ⊢
      cases hsv2 : (modelPrims X realPEParams).sigVerify (vecU8 b.idPub) (SignalPqxdh.encodeKEM (vecU8 b.kpkPub)) (vecU8 b.kpkSig) with
      | false => simp [hsv2] at hev; exact hev.symm
      | true =>
        simp only [hsv2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hev ⊢
        rw [hload, hs_none, Option.map_none, hst_ev.2.1, show realPEParams.C = realCrypto from rfl] at hev; dsimp only [] at hev
        have ht192 : t.toList.length = 192 := t.toList_length
        have h32_take : (t.toList.take 32).length = 32 := by simp [List.length_take, ht192]
        have hbase_kp : initKeyPairFromRaw32 (coinsDraw t.toList 32).1 (coinsDraw_fst_length t.toList 32) =
            keyPairOf realCrypto ⟨t.toList.take 32, h32_take⟩ :=
          congrArg (keyPairOf realCrypto) (Subtype.ext (coinsDraw_eq_take_of_le _ 32 (by omega)))
        rw [hbase_kp] at hev
        set idA := keyPairOf realCrypto st.me.idPriv with hidA_def
        set baseKp := keyPairOf realCrypto ⟨t.toList.take 32, h32_take⟩
        rw [isSameAccountBool_validPair hpair st.party ⟨idA.publicKey⟩ ⟨⟨b.idPub⟩⟩] at hev
        have hkem_mod : (modelPrims X realPEParams).kemEncaps (vecU8 b.kpkPub) (vecU8 (initiateKemCoins t)) =
            let (ct, ss) := realPqxdhPrims.encaps b.kpkPub (initiateKemCoins t); some (vecU8 ss, vecU8 ct) := by
          dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, SignalPqxdh.kyberPkLen]
          simp only [show ((vecU8 b.kpkPub).length == 1568) = true by simp [vecU8, b.kpkPub.toList_length], ↓reduceIte, u8Vec_vecU8]; rfl
        rw [hkem_mod]; dsimp only; set kemOut := realPqxdhPrims.encaps b.kpkPub (initiateKemCoins t)
        have hx_idA (pk : List.Vector (BitVec 8) 32) : (modelPrims X realPEParams).x25519 (vecU8 idA.privateKey.bytes) (vecU8 pk) = toU8 (x25519Ref idA.privateKey.bytes pk).toList := by
          dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims]; rw [u8Vec_vecU8, u8Vec_vecU8, show realPEParams.C.X = x25519Ref from rfl, x25519Ref_clampScalar]; rfl
        have hx_base (pk : List.Vector (BitVec 8) 32) : (modelPrims X realPEParams).x25519 (toU8 (t.toList.take 32)) (vecU8 pk) = toU8 (x25519Ref baseKp.privateKey.bytes pk).toList := by
          dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, baseKp, keyPairOf]; rw [u8Vec_toU8 _ 32 h32_take, u8Vec_vecU8]; rfl
        have hx_base_pub : (modelPrims X realPEParams).x25519Base (toU8 (t.toList.take 32)) = vecU8 baseKp.publicKey.bytes := by
          dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, baseKp, keyPairOf]; rw [u8Vec_toU8 _ 32 h32_take]; rfl
        rw [hx_idA b.spkPub, hx_base b.idPub, hx_base b.spkPub, hx_base_pub, toU8_bne_zero32, toU8_bne_zero32, toU8_bne_zero32]
        cases hdh1 : ((x25519Ref idA.privateKey.bytes b.spkPub).toList == List.replicate 32 0#8) with
        | true => rw [hdh1] at hev; simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hev ⊢; exact hev.symm
        | false =>
          rw [hdh1] at hev; simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hev ⊢
          cases hdh2 : ((x25519Ref baseKp.privateKey.bytes b.idPub).toList == List.replicate 32 0#8) with
          | true => rw [hdh2] at hev; simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hev ⊢; exact hev.symm
          | false =>
            rw [hdh2] at hev; simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hev ⊢
            cases hdh3 : ((x25519Ref baseKp.privateKey.bytes b.spkPub).toList == List.replicate 32 0#8) with
            | true => rw [hdh3] at hev; simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hev ⊢; exact hev.symm
            | false =>
              rw [hdh3] at hev; simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hev ⊢
              set dh4Mod := Option.map (fun x => (modelPrims X realPEParams).x25519 (toU8 (t.toList.take 32)) x.2)
                (Option.map (fun x => (u32 x.1, vecU8 x.2)) b.opk) with hdh4_def
              have hdh4_step : (evalRes = .err ∧ SignalPqxdh.dhOptNonZero dh4Mod = false) ∨
                  ∃ dh4Opt : Option (List (BitVec 8)), SignalPqxdh.dhOptNonZero dh4Mod = true ∧ dh4Mod = dh4Opt.map toU8 ∧
                    initAfterDh4 pops sops (initFsState (cliProcessInputs inp)).entries rName rDev b
                      (b.opk.map (·.1)) (b.opk.map (fun x => ⟨x.2⟩)) (t.toList.drop 32) ⟨idA.publicKey⟩ baseKp false
                      (x25519Ref idA.privateKey.bytes b.spkPub).toList (x25519Ref baseKp.privateKey.bytes b.idPub).toList
                      (x25519Ref baseKp.privateKey.bytes b.spkPub).toList dh4Opt = evalRes := by
                dsimp only [dh4Mod, inp, rName, rDev, peerAddr]; rcases hb_opk : b.opk with _ | ⟨_, opkV⟩
                · rw [hb_opk] at hev; dsimp only [Option.map, initAfterDh4, bundleDataOfFields] at hev ⊢; exact Or.inr ⟨none, rfl, rfl, hev⟩
                · rw [hb_opk] at hev; dsimp only [Option.map, SignalPqxdh.dhOptNonZero, initAfterDh4, bundleDataOfFields] at hev ⊢
                  rw [hx_base opkV, toU8_bne_zero32]
                  cases hz4 : ((x25519Ref baseKp.privateKey.bytes opkV).toList == List.replicate 32 0#8) with
                  | true => simp only [hz4, ↓reduceIte] at hev; exact Or.inl ⟨hev.symm, by simp⟩
                  | false => simp only [hz4, Bool.false_eq_true, ↓reduceIte] at hev; exact Or.inr ⟨some (x25519Ref baseKp.privateKey.bytes opkV).toList, by simp, rfl, hev⟩
              rcases hdh4_step with ⟨hev_err, h4f⟩ | ⟨dh4Opt, h4t, h4eq, hev_ok⟩
              · rw [h4f]; simp [hev_err]
              · rw [← hev_ok]; unfold initAfterDh4; dsimp only [bundleDataOfFields, inp, rName, rDev, peerAddr]
                rw [h4t, h4eq]; simp only [↓reduceIte, b.kpkPub.toList_length, bne_self_eq_false, Bool.false_eq_true]
                have h32_kc : (initKemCoins (t.toList.drop 32)).length = 32 := by simp
                have hkem_eq : pops.kyberEncaps b.kpkPub.toList (initKemCoins (t.toList.drop 32)) = (kemOut.1.toList, kemOut.2.toList) := by
                  rw [hlaws.kyberEncaps_eq b.kpkPub.toList _ b.kpkPub.toList_length h32_kc,
                      show (⟨b.kpkPub.toList, b.kpkPub.toList_length⟩ : List.Vector _ 1568) = b.kpkPub from Subtype.ext rfl,
                      show (⟨initKemCoins (t.toList.drop 32), h32_kc⟩ : List.Vector _ 32) = initiateKemCoins t from Subtype.ext (initKemCoins_eq_initiateKemCoins t)]
                simp only [hkem_eq, hlaws.deriveKeys_eq X]
                have hsec_eq : toU8 (initBuildSecrets (x25519Ref idA.privateKey.bytes b.spkPub).toList
                    (x25519Ref baseKp.privateKey.bytes b.idPub).toList (x25519Ref baseKp.privateKey.bytes b.spkPub).toList dh4Opt kemOut.2.toList) =
                    SignalPqxdh.buildSecrets (toU8 (x25519Ref idA.privateKey.bytes b.spkPub).toList)
                      (toU8 (x25519Ref baseKp.privateKey.bytes b.idPub).toList) (toU8 (x25519Ref baseKp.privateKey.bytes b.spkPub).toList)
                      (dh4Opt.map toU8) (vecU8 kemOut.2) := by
                  unfold initBuildSecrets SignalPqxdh.buildSecrets SignalPqxdh.F_X25519; cases dh4Opt <;> simp [toU8, vecU8]
                rw [hsec_eq]; unfold initializeInitiatorSession; dsimp (config := { zetaDelta := false }) only [bind, Except.bind, pure, Except.pure]
                set secrets := SignalPqxdh.buildSecrets (toU8 (x25519Ref idA.privateKey.bytes b.spkPub).toList)
                  (toU8 (x25519Ref baseKp.privateKey.bytes b.idPub).toList) (toU8 (x25519Ref baseKp.privateKey.bytes b.spkPub).toList) (dh4Opt.map toU8) (vecU8 kemOut.2)
                set dk := (modelPrims X realPEParams).hkdfDerive96 secrets
                obtain ⟨hrk32, _, hpqr32⟩ := hkdfDerive96_lengths X secrets
                have h32_send : ((t.toList.drop 160).take 32).length = 32 := by simp [List.length_drop, ht192]
                have hsend_kp : initKeyPairFromRaw32 (coinsDraw ((t.toList.drop 32).drop 128) 32).1 (coinsDraw_fst_length ((t.toList.drop 32).drop 128) 32) =
                    KeyPair.generate realCrypto (bytesToKey32 ((t.toList.drop 160).take 32)) := by
                  apply congrArg (keyPairOf realCrypto); apply Subtype.ext
                  have hcd : (coinsDraw ((t.toList.drop 32).drop 128) 32).1 = (t.toList.drop 160).take 32 := by
                    rw [List.drop_drop, coinsDraw_eq_take_of_le _ 32 (by simp [List.length_drop, ht192])]
                  exact hcd.trans (keyToBytes32_bytesToKey32 h32_send).symm
                rw [hsend_kp]; set sendKp := KeyPair.generate realCrypto (bytesToKey32 ((t.toList.drop 160).take 32)) with hsend_def
                have hcc_cli := hlaws.createChainEval_eq (bytesToKey32 (ofU8 dk.rootKey)) ⟨b.spkPub⟩ sendKp.privateKey
                rw [keyToBytes32_bytesToKey32 hrk32] at hcc_cli; rw [hcc_cli]
                rcases hcc : rootCreateChain realCrypto (bytesToKey32 (ofU8 dk.rootKey)) ⟨b.spkPub⟩ sendKp.privateKey with _ | ⟨sendRk, sendCk⟩
                · rfl
                · dsimp only [Except.map]; simp only [spqrInitialStateRes_a2b_false (ofU8 dk.pqrKey) hpqr32, hst_ev.2.2.1, hlaws.promotePrev_nil_none]
                  have hu_ek : (⟨u8Vec 32 (vecU8 baseKp.publicKey.bytes)⟩ : PublicKey) = baseKp.publicKey := by rw [u8Vec_vecU8]
                  have hu_ct : u8Vec 1568 (vecU8 kemOut.1) = kemOut.1 := u8Vec_vecU8 _
                  rw [hu_ek, hu_ct]
                  set x_out := initiatorRecordExtras st.me b baseKp.publicKey kemOut.1
                  set s_out := (((SessionState.new currentVersion ⟨idA.publicKey⟩ ⟨⟨b.idPub⟩⟩ sendRk
                      ((pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 (ofU8 dk.pqrKey)))).addReceiverChain
                      ⟨b.spkPub⟩ ⟨bytesToKey32 (ofU8 dk.chainKey), 0⟩).setSenderChain sendKp sendCk).setUnacknowledgedPreKeyMessage
                  set g_out : GhostState (List (BitVec 8)) := ⟨st.party, s_out, 0, [0]⟩
                  have hinit_ok : initiateState X realPEParams st.party st.me b t = some (x_out, g_out) := by
                    unfold initiateState SignalPqxdh.Model.initiateKeys initiateInput; rw [show realPEParams.C = realCrypto from rfl, ← hidA_def]
                    dsimp only [bind, Option.bind, pure, guard]
                    simp only [↓reduceIte, hsv1, hsv2, hkem_mod, hx_idA b.spkPub, hx_base b.idPub, hx_base b.spkPub, hx_base_pub, toU8_bne_zero32, hdh1, hdh2, hdh3, Bool.not_false]
                    rw [← hdh4_def, h4t, h4eq]; simp only [↓reduceIte]; unfold initializeInitiatorSession; dsimp only [bind, Except.bind, pure, Except.pure]; rw [← hsend_def, hcc, hu_ek, hu_ct]
                  have hR_out := ReachablePqxdhSessionFor.initiate (aA := aA) (aB := aB) X st.party st.me b t x_out g_out hinit_ok
                  have hsenc := hlaws.sessEnc_curr hR_out rfl
                  have hsd_eq : initBuildSessionState ⟨idA.publicKey⟩ (bundleDataOfFields b rDev) baseKp.publicKey sendKp (keyToBytes32 sendRk)
                      ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩ sendCk ((pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 (ofU8 dk.pqrKey)))
                      kemOut.1.toList st.me.regId = .ofSession (pqSessionOf x_out g_out) := rfl
                  rw [← hsd_eq] at hsenc; dsimp only [bundleDataOfFields, rDev, peerAddr] at hsenc
                  refine ⟨trivial, x_out, g_out, by simp only [hsenc, dirUpsert], rfl, ?_⟩
                  have := reachPqFor_encodeRecord_le_1209331_of_eq hR_out rfl; unfold FS_SAFE_MAX_FILESIZE; omega

theorem pksmParse_inner_tryFrom {body : List (BitVec 8)} {pm : PreKeySignalMessage} (h : pksmParse body = some pm) :
    SignalMessage.tryFrom protoSignalCodec pm.message.serialized = .ok pm.message := by
  rcases body with _ | ⟨_, rest⟩
  · simp [pksmParse] at h
  · dsimp only [pksmParse] at h; split_ifs at h
    rcases hd : decodeProto rest with _ | m
    · rw [hd] at h; cases h
    · rw [hd] at h; dsimp only at h
      rcases hbk : m.baseKey with _ | bk; · rw [hbk] at h; cases h
      rcases hik : m.identityKey with _ | ik; · rw [hbk, hik] at h; cases h
      rcases hmsg : m.message with _ | msg; · rw [hbk, hik, hmsg] at h; cases h
      rcases hsid : m.signedPreKeyId with _ | sid; · rw [hbk, hik, hmsg, hsid] at h; cases h
      rw [hbk, hik, hmsg, hsid] at h; dsimp only at h; split_ifs at h
      rcases h1 : PublicKey.deserialize bk with _ | _ <;> rcases h2 : PublicKey.deserialize ik with _ | _ <;>
        rcases h3 : SignalMessage.tryFrom protoSignalCodec msg with _ | _ <;> rw [h1, h2, h3] at h <;> try cases h
      dsimp only; rw [(signalMessage_tryFrom_bounds h3).1]; exact h3

theorem pkToE?_inv {pm : PreKeySignalMessage} {m : PreKeyMessageFields} (hpk : pkToE? pm = some m) :
    pm.messageVersion = 4#8 ∧ pm.registrationId = m.regId ∧ pm.preKeyId = m.opkId ∧
    pm.signedPreKeyId = m.spkId ∧ pm.kyberPayload = some ⟨m.kpkId, 8#8 :: m.kyberCt.toList⟩ ∧
    pm.baseKey = ⟨m.baseKey⟩ ∧ pm.identityKey = ⟨⟨m.idPub⟩⟩ ∧ m.inner = pm.message.serialized := by
  unfold pkToE? at hpk; split_ifs at hpk with hv4; have hmv := Classical.not_not.mp hv4
  rcases hkp : pm.kyberPayload with _ | kp
  · rw [hkp] at hpk; cases hpk
  · rw [hkp] at hpk; dsimp only at hpk
    rcases hct : pkVecTag? 8#8 1568 kp.ciphertext with _ | ct
    · rw [hct] at hpk; cases hpk
    · rw [hct] at hpk; injection hpk with hm; subst hm
      have hct_eq : kp.ciphertext = 8#8 :: ct.toList := by
        unfold pkVecTag? at hct; rcases hcl : kp.ciphertext with _ | ⟨_, _⟩ <;> rw [hcl] at hct
        · cases hct
        · dsimp only at hct; split_ifs at hct with hc; rcases hc with ⟨rfl, _⟩; injection hct with hv; subst hv; rfl
      rcases kp with ⟨_, _⟩; rcases pm.baseKey with ⟨_⟩; rcases pm.identityKey with ⟨⟨_⟩⟩
      dsimp only at hct_eq ⊢; rw [hct_eq]; exact ⟨hmv, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sessionTargetReady_and_post_of_parts_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB) (P : Party)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (sd : ProtoSessionData) (rc : BitVec 256)
    (hp : SessionDataParts sd) (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (htr_inv : ∀ selfS : Bool, ∀ tr : TripleRatchet (List (BitVec 8)), pops.trExtract sd selfS = .ok tr →
      RcsSeedInv tr.ratchet.receiverChains ∧ TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState ∧
      (selfS = false → tr.ratchet.maxForwardJumps ≤ 25000)) :
    let peerAddr := addrOfParty aA aB P.other
    let myAddr := addrOfParty aA aB P
    SessionTargetReady realCrypto.F realPqxdhPrims.K pops sd pm
      (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)
      (bytesOfString myAddr.name) (BitVec.ofNat 8 myAddr.device) (keyToBytes32 rc) ∧
    (∀ pt sd'', evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd pm.message .preKey
        (bytesOfString peerAddr.name) ((BitVec.ofNat 8 peerAddr.device).zeroExtend 32)
        (bytesOfString myAddr.name) ((BitVec.ofNat 8 myAddr.device).zeroExtend 32) (keyToBytes32 rc) = .ok (pt, sd'') →
      SessionDataBounded sd'') := by
  intro peerAddr myAddr; have hbd := sessionDataBounded_of_parts hp
  have hpost : ∀ pt sd'', evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd pm.message .preKey
      (bytesOfString peerAddr.name) ((BitVec.ofNat 8 peerAddr.device).zeroExtend 32)
      (bytesOfString myAddr.name) ((BitVec.ofNat 8 myAddr.device).zeroExtend 32) (keyToBytes32 rc) = .ok (pt, sd'') →
      SessionDataBounded sd'' := fun pt sd'' hev =>
    sessionDataBounded_of_parts (sessionDataParts_hsTryDecrypt hp
      (fun selfS tr htr => ⟨(htr_inv selfS tr htr).1, (htr_inv selfS tr htr).2.1⟩) (fun tr' => hlaws.trSessionAfter_apply tr' sd) hlaws.consumeMkEval_eq hev hlaws.dhRatchetEvict_eq hlaws.commitSpqrState_eq)
  have hcap_val : stdinCapBytes = 2 ^ 20 := rfl
  have hp_lt (Q : Party) : (bytesOfString (addrOfParty aA aB Q).name).length < 2 ^ 30 := by
    rw [bytesOfString_validCliName_length (validCliAddress_of_pair hpair Q)]; decide
  obtain ⟨_, _, _, hser_ge, hser_lt, hct_lt, hpq_lt, _⟩ := pksmParse_bounds hparse
  have htd_bnd : TryDecryptWithStateBounded realCrypto.F realPqxdhPrims.K pops sd pm.message
      (bytesOfString peerAddr.name) (bytesOfString myAddr.name) (keyToBytes32 rc) := by
    refine ⟨by rw [hp.1]; decide, by rw [hp.2.1]; decide, hp_lt _,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair P.other),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair P),
      by omega, by simp only [List.length_cons] at hcap; omega,
      by simp only [List.length_cons] at hcap; omega,
      by simp only [List.length_cons] at hcap; unfold MAX_MALLOC_REQ; omega,
      fun selfS tr htr => ?_⟩
    obtain ⟨hrc_inv, htight, hmfj⟩ := htr_inv selfS tr htr
    obtain ⟨rcs, hrcs_eq, _⟩ := hp.2.2.2.2.2.2.1
    have hpq_le := topStateTight_length_le realCrypto.F realPqxdhPrims.K htight
    exact ⟨⟨rcs, hrcs_eq⟩, chainsOk_of_rcsSeedInv hrc_inv,
      fun hself => hmfj (by
        rw [hself]; unfold evalIsSelfSend
        cases decodeIdentityKey sd.localIdentityPublic
        · rfl
        · split_ifs
          · rfl
          · cases decodeIdentityKey sd.remoteIdentityPublic
            · rfl
            · exact isSameAccountBool_validPair hpair P _ _),
      fun rs1 ck hs => (chainsOk_of_hsEvalDhRatchetStep (chainsOk_of_rcsSeedInv hrc_inv) hs hlaws.dhRatchetEvict_eq).2,
      by omega, hlaws.trPqrValid_topStateTight _ htight, by have := hrc_inv.1; omega,
      fun rc' hr' g hg => by have := (hrc_inv.2 rc' hr').2 g hg; omega, fun _ => by simp [keyToBytes32],
      Or.inl hlaws.allow_excuse, hlaws.allow_verify_mac, hlaws.allow_alloc_format, hlaws.allow_consume_mk,
      fun _ _ _ => hlaws.consumeMkDom_true _ _ _ _ _, fun _ _ _ _ _ => hlaws.consumeMkDom_true _ _ _ _ _⟩
  refine ⟨⟨hbd.1, hbd.2.2.2.2.2.2.2.2.1, hbd.2.1, hbd.2.2.1, htd_bnd,
    hlaws.tryDecryptPred_true _ _ _ _ _ _ _ _, hlaws.allow_set_session_state,
    fun selfS tr htr rc' hr' => chainsOk_of_rcsSeedInv (htr_inv selfS tr htr).1 rc' hr', fun pt sd'' hev => ?_⟩, hpost⟩
  have hb' := hpost pt sd'' hev
  refine ⟨hb'.1, hb'.2.2.2.2.2.2.2.2.1, fun ch hch => ?_, fun ch hch => ?_⟩
  · obtain ⟨_, _, _, hlen, hmk_ok⟩ := hb'.2.2.2.2.2.2.2.2.2.1 ch hch
    refine ⟨hlen, fun mk hmk => ?_⟩; obtain ⟨e1, e2, e3, h4⟩ := hmk_ok mk hmk; simp [e1, e2, e3, h4]
  · rw [(hb'.2.2.2.2.2.2.2.2.2.2.1 ch hch).2.2.2]; exact ⟨Nat.zero_le _, nofun⟩

theorem sessionTargetReady_of_reachPqFor {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))}
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} {rc : BitVec 256}
    (hR : ReachablePqxdhSessionFor realPEParams aA aB st.me x g₀) (hsess : g₀.session = g.session)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let sd := ProtoSessionData.ofSession (pqSessionOf x g)
    SessionTargetReady realCrypto.F realPqxdhPrims.K pops sd pm
      (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)
      (bytesOfString myAddr.name) (BitVec.ofNat 8 myAddr.device) (keyToBytes32 rc) ∧
    (∀ pt sd'', evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd pm.message .preKey
        (bytesOfString peerAddr.name) ((BitVec.ofNat 8 peerAddr.device).zeroExtend 32)
        (bytesOfString myAddr.name) ((BitVec.ofNat 8 myAddr.device).zeroExtend 32) (keyToBytes32 rc) = .ok (pt, sd'') →
      SessionDataBounded sd'') := by
  intro peerAddr myAddr sd; have inv := reachPqFor_invCli hR; have htight0 := reachPqFor_topStateTight hR
  exact sessionTargetReady_and_post_of_parts_for hlaws hpair st.party sd rc (sessionDataParts_reachPqFor hR hsess) hcap hparse
    fun selfS tr htr => by
      obtain ⟨_, hpqr_tr, hrcs_tr, hmfj⟩ := hlaws.trExtract_ok x g selfS tr htr
      exact ⟨⟨by rw [hrcs_tr, ← hsess]; exact inv.receiverChains_len, fun rc' hr' => by
        rw [hrcs_tr, ← hsess] at hr'; exact ⟨(inv.receiverChains_inv rc' hr').2.2.1, (inv.receiverChains_inv rc' hr').2.2.2⟩⟩,
        by rw [hpqr_tr, ← hsess]; exact htight0, hmfj⟩

theorem sessionTargetReady_of_bobInit_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} {k : ResponderPreKeySecrets} {body : List (BitVec 8)} {pm : PreKeySignalMessage}
    {m : PreKeyMessageFields} {dk : SignalPqxdh.DRKey} {rc : BitVec 256}
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm) :
    let peerAddr := addrOfParty aA aB st.party.other
    let myAddr := addrOfParty aA aB st.party
    let ourIk : IdentityKey := ⟨(keyPairOf realCrypto st.me.idPriv).publicKey⟩
    let ourSpk := keyPairOf realCrypto k.spkPriv
    let st0 := initializeRecipientSession (pqxdhSpqrSession realPEParams) ourIk ⟨⟨m.idPub⟩⟩ ourSpk
      (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey)) (bytesToKey32 (ofU8 dk.pqrKey))
    let bobSd := ProtoSessionData.ofSession (pqSessionOf (responderRecordExtras st.me m) ⟨st.party, st0, 1, [1]⟩)
    SessionTargetReady realCrypto.F realPqxdhPrims.K pops bobSd pm
      (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)
      (bytesOfString myAddr.name) (BitVec.ofNat 8 myAddr.device) (keyToBytes32 rc) ∧
    (∀ pt sd'', evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops bobSd pm.message .preKey
        (bytesOfString peerAddr.name) ((BitVec.ofNat 8 peerAddr.device).zeroExtend 32)
        (bytesOfString myAddr.name) ((BitVec.ofNat 8 myAddr.device).zeroExtend 32) (keyToBytes32 rc) = .ok (pt, sd'') →
      SessionDataBounded sd'') := by
  intro peerAddr myAddr ourIk ourSpk st0 bobSd
  set x0 := responderRecordExtras st.me m; set g0 : GhostState (List (BitVec 8)) := ⟨st.party, st0, 1, [1]⟩
  obtain ⟨hp_bob, htight_bob⟩ := sessionDataParts_bobInit realPEParams st.party st.me m ourIk ourSpk
    (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey)) (bytesToKey32 (ofU8 dk.pqrKey))
  exact sessionTargetReady_and_post_of_parts_for hlaws hpair st.party bobSd rc hp_bob hcap hparse
    fun selfS tr htr => by
      obtain ⟨_, hpqr_tr, hrcs_tr, hmfj⟩ := hlaws.trExtract_ok x0 g0 selfS tr htr
      have hg0_rc : g0.session.receiverChains = [] := rfl
      exact ⟨⟨by rw [hrcs_tr, hg0_rc]; decide, fun _ hr' => by rw [hrcs_tr, hg0_rc] at hr'; cases hr'⟩,
        by rw [hpqr_tr]; exact htight_bob, hmfj⟩

@[expose] noncomputable def bobPrekeyInitOpt (X : UnreachedPqxdhPrimitives) (st : PqParty) (m : PreKeyMessageFields) :
    Option (ResponderPreKeySecrets × SignalPqxdh.DRKey × SessionState (List (BitVec 8))) :=
  if !st.trusts ⟨⟨m.idPub⟩⟩ then none
  else match preKeysNamedBy st m with
    | none => none
    | some k => match SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams st.me k m) with
      | none => none
      | some dk =>
        let ourIk : IdentityKey := ⟨(keyPairOf realCrypto st.me.idPriv).publicKey⟩
        let ourSpk := keyPairOf realCrypto k.spkPriv
        some (k, dk, initializeRecipientSession (pqxdhSpqrSession realPEParams) ourIk ⟨⟨m.idPub⟩⟩ ourSpk
          (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey)) (bytesToKey32 (ofU8 dk.pqrKey)))

theorem processPrekey_untyped_none_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (rc : BitVec 256) (curr : Option ProtoSessionData)
    (hparse : pksmParse body = some pm) (huntyped : pkToE? pm = none)
    (hpm_false : pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (false, [], curr)) :
    handshakeProcessPrekeyEval pops
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
      pm (bytesOfString (addrOfParty aA aB st.party.other).name)
      (bytesOfString (addrOfParty aA aB st.party).name) [] [] [] [] [] [] curr = none := by
  have hpeer := (storesEval_pqInputsFor hpair hdom (cmd := .recv (addrOfParty aA aB st.party.other))
    (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil).2.2.2.1
  obtain ⟨_, hver34, _, _, _, _, _, _⟩ := pksmParse_bounds hparse
  have hite {α : Type} {c : Prop} [Decidable c] {x : Option α} (h : x = none) : (if c then none else x) = none := by rw [h, ite_self]
  unfold handshakeProcessPrekeyEval pqRecvInputsFor; rw [hpeer]; dsimp only
  apply hite; simp only [hpm_false]
  rcases hver34 with h3 | h4
  · simp [h3]
  · simp only [h4, show ((4#8 : BitVec 8) == 3#8) = false by decide, Bool.false_eq_true, ↓reduceIte]
    unfold pkToE? at huntyped; rw [h4] at huntyped; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at huntyped
    rcases evalGetSignedPreKey _ [] pm.signedPreKeyId with _ | spkRec; · rfl
    dsimp only; rcases curveKeyPairDecode spkRec.publicKey spkRec.privateKey with _ | ourSpkKp; · rfl
    dsimp only; rcases hkp : pm.kyberPayload with _ | kp; · rfl
    rw [hkp] at huntyped; dsimp only at huntyped ⊢
    have htag_none : pkVecTag? 8#8 1568 kp.ciphertext = none := by
      rcases ht : pkVecTag? 8#8 1568 kp.ciphertext with _ | _ <;> [rfl; (rw [ht] at huntyped; cases huntyped)]
    rcases evalGetKyberPreKey _ [] [] kp.preKeyId with _ | kpkRec; · rfl
    dsimp only; rcases kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey with _ | ⟨kpkPub, kpkSec⟩; · rfl
    dsimp only; rcases pm.preKeyId with _ | opkId
    · dsimp only; rcases evalGetIdentityKeyPair _ [] with _ | ⟨ourIk, ourIdSk⟩; · rfl
      dsimp only; obtain ⟨_, he_bob⟩ := hlaws.bobEval_untyped_err ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext none _ ourSpkKp htag_none; rw [he_bob]
    · dsimp only; rcases evalGetPreKey _ [] opkId with _ | opkRec; · rfl
      dsimp only; rcases curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey with _ | kp0; · rfl
      dsimp only [Except.toOption, Option.map]; rcases evalGetIdentityKeyPair _ [] with _ | ⟨ourIk, ourIdSk⟩; · rfl
      dsimp only; obtain ⟨_, he_bob⟩ := hlaws.bobEval_untyped_err ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext (some kp0) _ ourSpkKp htag_none; rw [he_bob]

theorem processPrekey_typed_eq_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (X : UnreachedPqxdhPrimitives)
    {aA aB : Address} (hpair : ValidAddressPair aA aB) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} {m : PreKeyMessageFields}
    (rc : BitVec 256) (curr : Option ProtoSessionData) (hpk : pkToE? pm = some m)
    (hpm_false : pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize = some (false, [], curr)) :
    let procRes := handshakeProcessPrekeyEval pops
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
      pm (bytesOfString (addrOfParty aA aB st.party.other).name)
      (bytesOfString (addrOfParty aA aB st.party).name) [] [] [] [] [] [] curr
    match bobPrekeyInitOpt X st m with
    | none => procRes = none
    | some (k, dk, st0) =>
      k.spkId = m.spkId ∧ k.kpkId = m.kpkId ∧
      SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams st.me k m) = some dk ∧
      (match List.lookup m.kpkId st.kyberOneTime with
        | some (some ky) => some ky | _ => (List.lookup m.kpkId st.kyberLastResort).map Prod.fst).isSome = true ∧
      (∀ j, m.opkId = some j → ∃ sk, List.lookup j st.oneTime = some (some sk)) ∧
      procRes = some (pops.promotePrev [] curr,
        ProtoSessionData.ofSession (pqSessionOf (responderRecordExtras st.me m) ⟨st.party, st0, 1, [1]⟩),
        some (m.kpkId, m.spkId), m.opkId) := by
  intro procRes
  have hst_ev := storesEval_pqInputsFor hpair hdom (cmd := .recv (addrOfParty aA aB st.party.other))
    (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil
  obtain ⟨hmv4, hreg_eq, hopk_eq, hspk_eq, hkyb_eq, hbk_eq, hik_eq, _⟩ := pkToE?_inv hpk
  dsimp only [procRes]; unfold handshakeProcessPrekeyEval bobPrekeyInitOpt pqRecvInputsFor
  rw [hst_ev.2.2.2.1]; dsimp only
  cases htr : st.trusts ⟨⟨m.idPub⟩⟩ with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    rw [ite_eq_left_iff.mpr fun h => absurd (by
      rw [hik_eq]; rcases hp : st.peerId with _ | kn
      · simp [PqParty.trusts, hp] at htr
      · simpa [PqParty.trusts, hp, identityKey_beq_eq_decide] using htr) h]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right_iff.mpr fun h => absurd h (by
      rw [hik_eq]; rcases hp : st.peerId with _ | kn
      · simp
      · simpa [PqParty.trusts, hp, identityKey_beq_eq_decide] using htr)]
    simp only [hpm_false]
    simp only [hmv4, show ((4#8 : BitVec 8) == 3#8) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [hspk_eq, hkyb_eq, hopk_eq, hbk_eq, hik_eq, hreg_eq, hst_ev.2.2.2.2.1 m.spkId, show realPEParams.C = realCrypto from rfl]
    rcases hspk_lk : List.lookup m.spkId st.signed with _ | spkKey
    · unfold preKeysNamedBy; simp [hspk_lk]
    · have hkpk_step : ∃ kpkOpt : Option PqKyberKey,
          preKeysNamedBy st m = (kpkOpt.bind fun k =>
            (match m.opkId with | none => some none | some j => match List.lookup j st.oneTime with | some (some sk) => some (some (j, sk)) | _ => none).map fun opk =>
              { spkId := m.spkId, spkPriv := spkKey.priv, kpkId := m.kpkId, kpkPub := k.pub, kpkSec := k.sec, opk }) ∧
          evalGetKyberPreKey
            (initFsState (cliProcessInputs (pqInputsFor realPEParams aA aB st
              (.recv (addrOfParty aA aB st.party.other)) [] (keyToBytes32 rc) (wirePrekey :: body)))).entries
            [] [] m.kpkId =
            (Option.map (fun k => ⟨m.kpkId, kyberKey k.pub, 0x08#8 :: k.sec.toList, k.sig.toList, k.timestamp⟩) kpkOpt) ∧
          (kpkOpt.isSome = true →
            (match List.lookup m.kpkId st.kyberOneTime with
              | some (some ky) => some ky | _ => Option.map Prod.fst (List.lookup m.kpkId st.kyberLastResort)).isSome = true) := by
        rw [hst_ev.2.2.2.2.2.2 m.kpkId]; unfold preKeysNamedBy; rw [hspk_lk]
        rcases List.lookup m.kpkId st.kyberOneTime with _ | (_ | k) <;>
          rcases List.lookup m.kpkId st.kyberLastResort with _ | ⟨_, _⟩ <;> refine ⟨_, rfl, rfl, ?_⟩ <;> simp
      rcases hkpk_step with ⟨kpkOpt, hk1, hk2, hk3⟩
      dsimp only [Option.map]; rw [curveKeyPairDecode_keyPairOf spkKey.priv]; dsimp only
      rw [hk1, hk2]; rcases kpkOpt with _ | kpkKey
      · rfl
      · dsimp only [Option.bind, Option.map]; rw [kemKeyPairOpt_kyberKey kpkKey.pub kpkKey.sec]; dsimp only
        rcases hopk_m : m.opkId with _ | j
        · dsimp only [Option.map]; rw [hst_ev.2.1, hst_ev.2.2.1, show realPEParams.C = realCrypto from rfl]; dsimp only
          rw [isSameAccountBool_validPair hpair st.party ⟨(keyPairOf realCrypto st.me.idPriv).publicKey⟩ ⟨⟨m.idPub⟩⟩]
          let kSec : ResponderPreKeySecrets := { spkId := m.spkId, spkPriv := spkKey.priv, kpkId := m.kpkId, kpkPub := kpkKey.pub, kpkSec := kpkKey.sec, opk := none }
          have hbob_law := hlaws.bobEval_typed_eq X st.party st.me kSec m rfl rfl (fun _ _ _ h => nomatch h) (by simp [kSec, hopk_m]); dsimp only [kSec, Option.map] at hbob_law
          rcases hacc : SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams st.me kSec m) with _ | dk <;> rw [hacc] at hbob_law
          · obtain ⟨_, he_b⟩ := hbob_law; rw [he_b]
          · obtain ⟨_, he_b, hbob_sd⟩ := hbob_law; rw [he_b]; dsimp only; rw [hbob_sd]; exact ⟨rfl, rfl, hacc, hk3 rfl, nofun, rfl⟩
        · dsimp only; rw [hst_ev.2.2.2.2.2.1 j, show realPEParams.C = realCrypto from rfl]
          cases hlk_o : List.lookup j st.oneTime with
          | none => rfl
          | some o =>
            cases o with | none => rfl | some sk =>
              simp only [curveKeyPairDecode_keyPairOf, Except.toOption]
              rw [hst_ev.2.1, hst_ev.2.2.1, show realPEParams.C = realCrypto from rfl]; dsimp only
              rw [isSameAccountBool_validPair hpair st.party ⟨(keyPairOf realCrypto st.me.idPriv).publicKey⟩ ⟨⟨m.idPub⟩⟩]
              let kSec : ResponderPreKeySecrets := { spkId := m.spkId, spkPriv := spkKey.priv, kpkId := m.kpkId, kpkPub := kpkKey.pub, kpkSec := kpkKey.sec, opk := some (j, sk) }
              have hbob_law := hlaws.bobEval_typed_eq X st.party st.me kSec m rfl rfl (by rintro _ _ _ ⟨rfl, rfl⟩ h; rw [hopk_m] at h; cases h; rfl) (by simp [kSec, hopk_m]); dsimp only [kSec, Option.map] at hbob_law
              rcases hacc : SignalPqxdh.Model.acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams st.me kSec m) with _ | dk <;> rw [hacc] at hbob_law
              · obtain ⟨_, he_b⟩ := hbob_law; rw [he_b]
              · obtain ⟨_, he_b, hbob_sd⟩ := hbob_law; rw [he_b]; dsimp only; rw [hbob_sd]
                exact ⟨rfl, rfl, hacc, hk3 rfl, by rintro _ ⟨rfl⟩; exact ⟨sk, hlk_o⟩, rfl⟩

/-! ## 4. `concreteHrmModelOps`, `.gib2` Budgets, `cliExecPre`/`cliExecEval`, & Loadability -/

@[expose] noncomputable def concreteHrmModelOps (pops : CliProtocolModelOps)
    (sops : CliStoresSpqrOps) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat) : CliHrmModelOps where
  initDom := handshakeInitDom realCrypto.F realPqxdhPrims.K pops sops
  initEval := handshakeInitEval realCrypto.F realPqxdhPrims.K pops sops
  decPrekeyDom := handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops
  decPrekeyEval := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops
  encDom := ratchetEncFullDom realCrypto.F realPqxdhPrims.K pops sops
  encEval := ratchetEncEval realCrypto.F realPqxdhPrims.K pops sops
  decSignalDom := ratchetDecSignalDom realCrypto.F realPqxdhPrims.K pops sops
  decSignalEval := ratchetDecSignalEval realCrypto.F realPqxdhPrims.K pops sops
  initPhys := initPhys; initSlots := initSlots; hrmPhys := hrmPhys; hrmSlots := hrmSlots; hrmStack := hrmStack

@[expose] noncomputable def defaultHrmModelOps (pops : CliProtocolModelOps)
    (sops : CliStoresSpqrOps) (hrmStack : Nat) : CliHrmModelOps :=
  concreteHrmModelOps pops sops (handshakeInitPhys pops sops) (handshakeInitSlots pops sops)
    (fun n => Nat.max (handshakeDecPrekeyPhys pops sops n) (ratchetPhys pops sops n))
    (fun n => Nat.max (handshakeDecPrekeySlots pops sops n) (ratchetSlots pops sops n)) hrmStack

private theorem nmax_le {a b c : Nat} (h1 : a ≤ c) (h2 : b ≤ c) : Nat.max a b ≤ c := by change max a b ≤ c; omega
private theorem nmax_mono {a1 a2 b1 b2 : Nat} (h1 : a1 ≤ a2) (h2 : b1 ≤ b2) : Nat.max a1 b1 ≤ Nat.max a2 b2 := by change max a1 b1 ≤ max a2 b2; omega
private theorem le_nmax_l (a b : Nat) : a ≤ Nat.max a b := by change a ≤ max a b; omega
private theorem le_nmax_r (a b : Nat) : b ≤ Nat.max a b := by change b ≤ max a b; omega

theorem mainValidPhys_default_le (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (hrmStack otrMaxPhys : Nat) (hotr : ∀ n ≤ STDIN_CAP, sops.otrPhys n ≤ otrMaxPhys)
    (hbound :
      4 * IO_STEP_PHYS + 2 * IO_CALL_PHYS + COMMIT_PHYS +
        Nat.max (CLI_RUN_FIXED_PHYS + handshakeInitPhys pops sops)
          (DIR_GET_PHYS + 6 * 1200000 + Nat.max (STDIN_CAP + 65537) pops.tryFromPhys +
            Nat.max (handshakeDecPrekeyPhys pops sops STDIN_CAP)
              (48000000 + 6 * pops.callPhys +
                Nat.max otrMaxPhys (pops.consumeMkPhys + pops.spqrRecvPhys + 7 * pops.callPhys + 5500000 + STDIN_CAP) +
                2 * sops.sessPollPhys + 2 * sops.pollPhys)) ≤ 2 ^ 30)
    (stdinLen : Nat) :
    mainValidPhys (cliRunPhys pops (defaultHrmModelOps pops sops hrmStack)) stdinLen ≤ 2 ^ 30 := by
  set rhs := Nat.max (CLI_RUN_FIXED_PHYS + handshakeInitPhys pops sops)
    (DIR_GET_PHYS + 6 * 1200000 + Nat.max (STDIN_CAP + 65537) pops.tryFromPhys +
      Nat.max (handshakeDecPrekeyPhys pops sops STDIN_CAP)
        (48000000 + 6 * pops.callPhys +
          Nat.max otrMaxPhys (pops.consumeMkPhys + pops.spqrRecvPhys + 7 * pops.callPhys + 5500000 + STDIN_CAP) +
          2 * sops.sessPollPhys + 2 * sops.pollPhys))
  have hk_hrm : ∀ m ≤ STDIN_CAP,
      Nat.max (handshakeDecPrekeyPhys pops sops m) (ratchetPhys pops sops m) ≤
        Nat.max (handshakeDecPrekeyPhys pops sops STDIN_CAP)
          (48000000 + 6 * pops.callPhys +
            Nat.max otrMaxPhys (pops.consumeMkPhys + pops.spqrRecvPhys + 7 * pops.callPhys + 5500000 + STDIN_CAP) +
            2 * sops.sessPollPhys + 2 * sops.pollPhys) := fun m hm =>
    nmax_mono
      (by unfold handshakeDecPrekeyPhys; exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
              (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.add_le_add_left hm _) (Nat.le_max_right _ _)⟩) _) _) _) _) _) _)
      (by unfold ratchetPhys; exact Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.add_le_add_left (nmax_mono (hotr m hm) (Nat.add_le_add_left hm _)) _) _) _)
  have hk_run : ∀ k ≤ STDIN_CAP, cliRunPhys pops (defaultHrmModelOps pops sops hrmStack) k ≤ rhs := by
    intro k hk; unfold cliRunPhys cliRunInitPhys cliRunSendPhys cliRunRecvPhys defaultHrmModelOps concreteHrmModelOps; dsimp only
    refine nmax_le (le_nmax_l _ _) (nmax_le ?_ ?_)
    · refine Nat.le_trans ?_ (le_nmax_r _ _); rw [Nat.add_assoc (DIR_GET_PHYS + 6 * 1200000) k 65537]
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right hk 65537) (le_nmax_l _ _)) _) (hk_hrm k hk)
    · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left (le_nmax_r _ _) _) (hk_hrm (k - 1) (Nat.le_trans (Nat.sub_le _ _) hk))) (le_nmax_r _ _)
  have hmax := nmax_le (hk_run 0 (Nat.zero_le _)) (hk_run (Nat.min STDIN_CAP stdinLen) (Nat.min_le_left _ _))
  unfold mainValidPhys; exact Nat.le_trans (by rw [Nat.add_right_comm _ _ COMMIT_PHYS]; exact Nat.add_le_add_left hmax _) hbound

theorem mainValidSlots_default_le (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (hrmStack otrMaxSlots : Nat) (hotr : ∀ n ≤ STDIN_CAP, sops.otrSlots n ≤ otrMaxSlots)
    (hbound :
      4 * IO_STEP_SLOTS + 2 * IO_CALL_SLOTS + COMMIT_SLOTS +
        Nat.max (CLI_RUN_FIXED_SLOTS + handshakeInitSlots pops sops)
          (DIR_GET_SLOTS + 6 * 32 + pops.tryFromSlots +
            Nat.max (handshakeDecPrekeySlots pops sops 0)
              (18000 + 6 * pops.callSlots +
                Nat.max otrMaxSlots (pops.consumeMkSlots + pops.spqrRecvSlots + 7 * pops.callSlots + 320) +
                2 * sops.sessPollSlots + 2 * sops.pollSlots)) ≤ 130800)
    (stdinLen : Nat) :
    mainValidSlots (cliRunSlots pops (defaultHrmModelOps pops sops hrmStack)) stdinLen ≤ 130800 := by
  set rhs := Nat.max (CLI_RUN_FIXED_SLOTS + handshakeInitSlots pops sops)
    (DIR_GET_SLOTS + 6 * 32 + pops.tryFromSlots +
      Nat.max (handshakeDecPrekeySlots pops sops 0)
        (18000 + 6 * pops.callSlots +
          Nat.max otrMaxSlots (pops.consumeMkSlots + pops.spqrRecvSlots + 7 * pops.callSlots + 320) +
          2 * sops.sessPollSlots + 2 * sops.pollSlots))
  have hk_hrm : ∀ m ≤ STDIN_CAP,
      Nat.max (handshakeDecPrekeySlots pops sops m) (ratchetSlots pops sops m) ≤
        Nat.max (handshakeDecPrekeySlots pops sops 0)
          (18000 + 6 * pops.callSlots +
            Nat.max otrMaxSlots (pops.consumeMkSlots + pops.spqrRecvSlots + 7 * pops.callSlots + 320) +
            2 * sops.sessPollSlots + 2 * sops.pollSlots) := fun m hm =>
    nmax_mono (Nat.le_refl _) (by unfold ratchetSlots; exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (nmax_mono (hotr m hm) (Nat.le_refl _)) _) _) _)
  have hk_run : ∀ k ≤ STDIN_CAP, cliRunSlots pops (defaultHrmModelOps pops sops hrmStack) k ≤ rhs := by
    intro k hk; unfold cliRunSlots cliRunInitSlots cliRunMsgSlots defaultHrmModelOps concreteHrmModelOps; dsimp only
    exact nmax_le (le_nmax_l _ _) (Nat.le_trans (Nat.add_le_add_left (nmax_le (hk_hrm (k - 1) (Nat.le_trans (Nat.sub_le _ _) hk)) (hk_hrm k hk)) _) (le_nmax_r _ _))
  have hmax := nmax_le (hk_run 0 (Nat.zero_le _)) (hk_run (Nat.min STDIN_CAP stdinLen) (Nat.min_le_left _ _))
  unfold mainValidSlots; exact Nat.le_trans (by rw [Nat.add_right_comm _ _ COMMIT_SLOTS]; exact Nat.add_le_add_left hmax _) hbound

@[expose] def cmdAddrBytes : Cmd → List (BitVec 8)
  | .init peer _ | .send peer | .recv peer | .keygen peer _ => bytesOfString peer.text
@[expose] def cmdEffInput (cmd : Cmd) (origStdin : List (BitVec 8)) : List (BitVec 8) :=
  match cmd with | .init _ _ | .keygen _ _ => [] | .send _ | .recv _ => origStdin
@[expose] def cmdWithinStdinCap (cmd : Cmd) (origStdin : List (BitVec 8)) : Bool :=
  match cmd with | .init _ _ | .keygen _ _ => true | .send _ | .recv _ => decide (origStdin.length ≤ STDIN_CAP)
@[expose] def cmdIsSend : Cmd → Bool | .send _ => true | _ => false
@[expose] def cmdToCallVal (cmd : Cmd) (peerName : List (BitVec 8)) (peerDev : BitVec 8) : CliCallVal :=
  match cmd with
  | .init _ b => .init peerName peerDev (bytesOfString b)
  | .send _ => .send peerName peerDev | .recv _ => .recv peerName peerDev
  | .keygen _ n => .keygen peerName peerDev (BitVec.ofNat 32 n)

@[expose] def cliExecPre
    (rd : (FsPath → Option FsEntry) → CliCallVal → StoresState → List (BitVec 8) → List (BitVec 8) → Prop)
    (re : (FsPath → Option FsEntry) → CliCallVal → StoresState → List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (cmd : Cmd) (entries : FsPath → Option FsEntry) (coins origStdin : List (BitVec 8)) : Prop :=
  ∀ peerName peerDev, parseCliAddress uuidTryParse (cmdAddrBytes cmd) = some (peerName, peerDev) →
    coins.length ≤ FILE_CAP → cmdWithinStdinCap cmd origStdin = true →
    ¬ (cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length) →
    rd entries (cmdToCallVal cmd peerName peerDev) {} (cmdEffInput cmd origStdin) coins ∧
    (∀ st' out, re entries (cmdToCallVal cmd peerName peerDev) {} (cmdEffInput cmd origStdin) coins = .ok (st', out) →
      CommitStoresValid entries st')

@[expose] def cliExecEval
    (re : (FsPath → Option FsEntry) → CliCallVal → StoresState → List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8)))
    (cmd : Cmd) (fs0 : FsState) (coins origStdin : List (BitVec 8)) : Outcome :=
  match parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
  | none => .exited 2 [] (fsView fs0)
  | some (peerName, peerDev) =>
    if coins.length ≤ FILE_CAP ∧ cmdWithinStdinCap cmd origStdin = true then
      if cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length then .exited 1 [] (fsView fs0)
      else match re fs0.entries (cmdToCallVal cmd peerName peerDev) {} (cmdEffInput cmd origStdin) coins with
        | .panic => .aborted | .err => .exited 1 [] (fsView fs0)
        | .ok (st', out) => .exited 0 out (fsView { fs0 with entries := commitStoresEntries fs0.entries st' })
    else .exited 2 [] (fsView fs0)

theorem pqInputs_dirs_loadable (W : PEParams) (st : PqParty) (cmd : Cmd)
    (extra : List (String × List (BitVec 8))) (coins stdin : List (BitVec 8))
    (hd : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir) :
    ∀ d ∈ (pqInputs W st cmd extra coins stdin).dirs, LoadablePath d := by
  intro d hmem; dsimp only [pqInputs] at hmem; rw [List.mem_append] at hmem; unfold LoadablePath
  rcases hmem with hp | hex
  · revert d hp; decide
  · rw [hd d hex, bundleDir]; decide

theorem publicBundle_files_loadable (b : PreKeyBundleFields) :
    ∀ f ∈ (publicBundleOf b).files bundleDir, LoadableFile f := by
  intro f hf; have hlt := (bundleFilesFlat_publicBundle b f hf).2
  refine ⟨?_, by unfold MAX_LFS_FILESIZE; omega⟩
  unfold PublicBundle.files publicBundleOf bundleDir at hf; unfold LoadablePath
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with (rfl | rfl | rfl | rfl) | hf_opk <;> try (dsimp only; decide)
  cases hopk : b.opk with
  | none => simp [hopk] at hf_opk
  | some ik => rcases ik with ⟨_, _⟩; simp only [hopk, Option.map, List.mem_singleton] at hf_opk; subst hf_opk; dsimp only; decide

theorem stores_rebuild_eq (s : StoresState) (hs0 : s.signed = [] ∧ s.pubDir = []) :
    ({ identityOwn := s.identityOwn, identityPeers := s.identityPeers, kyberOneTime := s.kyberOneTime,
       kyberLastResort := s.kyberLastResort, oneTime := s.oneTime, sessions := s.sessions } : StoresState) = s := by
  cases s; dsimp only at hs0 ⊢; rw [hs0.1, hs0.2]

theorem inputsFsValid_iff_loadable (i : Inputs) :
    InputsFsValid i ↔ (∀ d ∈ i.dirs, LoadablePath d) ∧ (∀ f ∈ i.files, LoadableFile f) := by
  unfold InputsFsValid LoadablePath LoadableFile
  simp only [List.any_eq_false, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, Bool.not_eq_true, not_not]
  exact ⟨fun ⟨hd, hf⟩ => ⟨hd, fun f hm => ⟨(hf f hm).1, (hf f hm).2⟩⟩, fun ⟨hd, hf⟩ => ⟨hd, fun f hm => ⟨(hf f hm).1, (hf f hm).2⟩⟩⟩

theorem pqCmd_argv_valid_for {addr : Address} (hv : ValidCliAddress addr) (cmd : Cmd)
    (hc : cmd = .init addr bundleDir ∨ cmd = .send addr ∨ cmd = .recv addr) :
    (∀ a ∈ cmd.argv, PrintableAsciiArg a) ∧ ArgvFitsInitialStack cmd.argv ∧
    parseCliAddress uuidTryParse (cmdAddrBytes cmd) = some (bytesOfString addr.name, BitVec.ofNat 8 addr.device) := by
  obtain ⟨ha, hf⟩ := argv_valid_of_validCliAddress hv cmd (hc.imp id (fun h => h.imp id Or.inl))
  exact ⟨ha, hf, by rcases hc with rfl | rfl | rfl <;> exact parseCliAddress_validCliAddress hv⟩

private theorem file_cap_val : FILE_CAP = 2097152 := rfl
private theorem stdin_cap_eq : STDIN_CAP = stdinCapBytes := rfl

private theorem cliRun_recv_2 (hops : CliHrmModelOps) (entries : FsPath → Option FsEntry)
    (rName lName : List (BitVec 8)) (rDev lDev : BitVec 8) (body tape : List (BitVec 8))
    (hres : resolveOwnAddress? entries [] = some (lName, lDev)) :
    cliRunDom hops entries (.recv rName rDev) {} (2#8 :: body) tape =
      (DirValidRead entries [] [] addressFileBytes ∧
        ∀ sm, SignalMessage.tryFrom protoSignalCodec body = .ok sm →
          hops.decSignalDom entries sm rName rDev lName lDev [] [] [] tape) ∧
    cliRunEval hops entries (.recv rName rDev) {} (2#8 :: body) tape =
      (match SignalMessage.tryFrom protoSignalCodec body with
       | .error _ => .err
       | .ok sm => match hops.decSignalEval entries sm rName rDev lName lDev [] [] [] tape with
         | .panic => .panic | .err => .err
         | .ok (pt, c1, c2, c3) => .ok ({ identityOwn := c1, identityPeers := c2, sessions := c3 }, pt)) := by
  unfold cliRunDom cliRunEval; rw [hres]; exact ⟨rfl, rfl⟩

private theorem cliRun_recv_3 (hops : CliHrmModelOps) (entries : FsPath → Option FsEntry)
    (rName lName : List (BitVec 8)) (rDev lDev : BitVec 8) (body tape : List (BitVec 8))
    (hres : resolveOwnAddress? entries [] = some (lName, lDev)) :
    cliRunDom hops entries (.recv rName rDev) {} (3#8 :: body) tape =
      (DirValidRead entries [] [] addressFileBytes ∧
        ∀ pm, pksmParse body = some pm →
          hops.decPrekeyDom entries pm rName rDev lName lDev [] [] [] [] [] [] [] tape) ∧
    cliRunEval hops entries (.recv rName rDev) {} (3#8 :: body) tape =
      (match pksmParse body with
       | none => .err
       | some pm => match hops.decPrekeyEval entries pm rName rDev lName lDev [] [] [] [] [] [] [] tape with
         | .panic => .panic | .err => .err
         | .ok (pt, c1, c2, c3, c4, c5, c6) =>
           .ok ({ identityOwn := c1, identityPeers := c2, kyberOneTime := c3, kyberLastResort := c4, oneTime := c5, sessions := c6 }, pt)) := by
  unfold cliRunDom cliRunEval; rw [hres]; exact ⟨rfl, rfl⟩

private theorem cliRun_recv_other_eq (hops : CliHrmModelOps) (entries : FsPath → Option FsEntry)
    (rName lName : List (BitVec 8)) (rDev lDev : BitVec 8) (c tape : List (BitVec 8))
    (hres : resolveOwnAddress? entries [] = some (lName, lDev))
    (hn2 : c.head? ≠ some 2#8) (hn3 : c.head? ≠ some 3#8) :
    cliRunDom hops entries (.recv rName rDev) {} c tape = (DirValidRead entries [] [] addressFileBytes ∧ True) ∧
    cliRunEval hops entries (.recv rName rDev) {} c tape = .err := by
  unfold cliRunDom cliRunEval; rw [hres]; dsimp only
  exact ⟨by congr 1; split <;> [exact absurd rfl hn2; exact absurd rfl hn3; rfl],
         by split <;> [exact absurd rfl hn2; exact absurd rfl hn3; rfl]⟩

/-! ## 5. Plan-3 `FsReadEquiv` Transfer Engine -/

private abbrev EntriesReadEquiv (e₁ e₂ : FsPath → Option FsEntry) : Prop :=
  FsReadEquiv { entries := e₁ } { entries := e₂ }

private theorem entriesReadEquiv_symm {e₁ e₂ : FsPath → Option FsEntry} (h : EntriesReadEquiv e₁ e₂) :
    EntriesReadEquiv e₂ e₁ :=
  ⟨fun p hnp hbk => (h.1 p hnp hbk).symm, fun i => (h.2 i).elim (fun he => Or.inl he.symm) (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)⟩

private theorem fsState_files_of_ne_nil (e : FsPath → Option FsEntry) {p : String} (hne : normalizePath p ≠ []) :
    ({ entries := e } : FsState).files p = e (normalizePath p) := by
  unfold FsState.files FsState.getEntry; cases hn : normalizePath p with | nil => exact absurd hn hne | cons _ _ => rfl

private theorem entriesReadEquiv_files_props {e₁ e₂ : FsPath → Option FsEntry}
    (heq : EntriesReadEquiv e₁ e₂) {p : String} (hnp : isPublicPath p = false) :
    (({ entries := e₁ } : FsState).files p ≠ some .dir ↔ ({ entries := e₂ } : FsState).files p ≠ some .dir) ∧
    (({ entries := e₁ } : FsState).files p = some .dir → ({ entries := e₂ } : FsState).files p = some .dir) ∧
    ((match ({ entries := e₁ } : FsState).files p with | none => some [] | some (.file c) => if c.length ≤ FILE_CAP then some c else none | some .dir => none) =
     (match ({ entries := e₂ } : FsState).files p with | none => some [] | some (.file c) => if c.length ≤ FILE_CAP then some c else none | some .dir => none)) := by
  by_cases hbk : isBaseKeysPath p
  · rcases hbk with ⟨i, hi⟩
    have hfiles (e : FsPath → Option FsEntry) : ({ entries := e } : FsState).files p = ({ entries := e } : FsState).files (baseKeysFile i) := by
      unfold FsState.files; rw [hi]
    rw [hfiles e₁, hfiles e₂]; rcases heq.2 i with h | ⟨h1, h2⟩
    · rw [h]; exact ⟨Iff.rfl, id, rfl⟩
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  · rw [heq.1 p hnp hbk]; exact ⟨Iff.rfl, id, rfl⟩

private theorem entriesReadEquiv_props {e₁ e₂ : FsPath → Option FsEntry}
    (heq : EntriesReadEquiv e₁ e₂) {p : String} (hnp : isPublicPath p = false) (hne : normalizePath p ≠ []) :
    (e₁ (normalizePath p) ≠ some .dir ↔ e₂ (normalizePath p) ≠ some .dir) ∧
    (e₁ (normalizePath p) = some .dir → e₂ (normalizePath p) = some .dir) ∧
    ((match e₁ (normalizePath p) with | none => some [] | some (.file c) => if c.length ≤ FILE_CAP then some c else none | some .dir => none) =
     (match e₂ (normalizePath p) with | none => some [] | some (.file c) => if c.length ≤ FILE_CAP then some c else none | some .dir => none)) := by
  have h := entriesReadEquiv_files_props heq hnp
  rwa [fsState_files_of_ne_nil e₁ hne, fsState_files_of_ne_nil e₂ hne] at h

theorem fsReadEquiv_coins_entry {fs₁ fs₂ : FsState} {coins : List (BitVec 8)}
    (heq : FsReadEquiv fs₁ fs₂) (h : fs₁.entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coins)) :
    fs₂.entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coins) := by
  have hnp : isPublicPath (cStringOfBytes coinsPathBytes) = false := by rw [cStringOfBytes_static.2.2.2.1]; decide
  have hne : normalizePath (cStringOfBytes coinsPathBytes) ≠ [] := by rw [cStringOfBytes_static.2.2.2.1]; decide
  have hnbk : ¬ isBaseKeysPath (cStringOfBytes coinsPathBytes) := by
    rintro ⟨i, hi⟩; rw [cStringOfBytes_static.2.2.2.1] at hi
    have hbk : (normalizePath (baseKeysFile i)).head? = some "last-resort-kyber-pre-keys" := by
      unfold baseKeysFile; exact normalizePath_head_slash "last-resort-kyber-pre-keys" (toString i.toNat ++ ".base-keys") (by decide) (by decide)
    rw [(by decide : normalizePath "coins" = ["coins"])] at hi; rw [← hi] at hbk; simp at hbk
  have he := heq.1 (cStringOfBytes coinsPathBytes) hnp hnbk
  have h1 : fs₁.files (cStringOfBytes coinsPathBytes) = fs₁.entries (normalizePath (cStringOfBytes coinsPathBytes)) := fsState_files_of_ne_nil fs₁.entries hne
  have h2 : fs₂.files (cStringOfBytes coinsPathBytes) = fs₂.entries (normalizePath (cStringOfBytes coinsPathBytes)) := fsState_files_of_ne_nil fs₂.entries hne
  rw [h1, h2] at he; exact he.symm.trans h

private theorem splitSlash_go_mem_no_slash (cs : List Char) :
    ∀ (cur : List Char), '/' ∉ cur → ∀ s ∈ AsmCore.splitSlash.go cur cs, '/' ∉ s.toList := by
  induction cs with
  | nil => intro cur hcur s hs; unfold AsmCore.splitSlash.go at hs; rw [List.mem_singleton] at hs; subst hs; rw [String.toList_ofList]; exact fun hm => hcur (List.mem_reverse.mp hm)
  | cons c rest ih =>
    intro cur hcur s hs
    by_cases hc : c = '/'
    · subst hc; conv at hs => unfold AsmCore.splitSlash.go
      rcases List.mem_cons.mp hs with rfl | hs'
      · rw [String.toList_ofList]; exact fun hm => hcur (List.mem_reverse.mp hm)
      · exact ih [] (by simp) s hs'
    · have hstep : AsmCore.splitSlash.go cur (c :: rest) = AsmCore.splitSlash.go (c :: cur) rest := by
        conv_lhs => unfold AsmCore.splitSlash.go
        split
        · contradiction
        · rename_i heq'; exact absurd (List.cons.inj heq').1 hc
        · rename_i heq'; obtain ⟨rfl, rfl⟩ := List.cons.inj heq'; rfl
      rw [hstep] at hs
      exact ih (c :: cur) (fun hm => (List.mem_cons.mp hm).elim (fun h => hc h.symm) hcur) s hs

private theorem normalizePath_cons_slash {x : String} (t : String) (hne : x ≠ "") (hndot : x ≠ ".") (hns : '/' ∉ x.toList) :
    normalizePath (x ++ "/" ++ t) = x :: normalizePath t := by
  have hsplit : splitSlash (x ++ "/" ++ t) = x :: splitSlash t := by
    unfold splitSlash; rw [show (x ++ "/" ++ t).toList = x.toList ++ '/' :: t.toList by rw [String.toList_append, String.toList_append]; simp]
    rw [splitSlash_go_append_slash x.toList [] t.toList hns]; simp [String.ofList_toList]
  have hne' : x.isEmpty = false := by cases hb : x.isEmpty <;> [rfl; exact absurd (String.isEmpty_iff.mp hb) hne]
  unfold normalizePath; rw [hsplit]; simp [hne', hndot]

private theorem exists_string_normalizePath (q : FsPath) :
    (∀ s ∈ q, s ≠ "" ∧ s ≠ "." ∧ '/' ∉ s.toList) → ∃ p : String, normalizePath p = q := by
  induction q with
  | nil => intro _; exact ⟨"", by decide⟩
  | cons x rest ih =>
    intro hq; obtain ⟨hne, hndot, hns⟩ := hq x (List.mem_cons_self ..)
    cases rest with
    | nil =>
      have hne' : x.isEmpty = false := by cases hb : x.isEmpty <;> [rfl; exact absurd (String.isEmpty_iff.mp hb) hne]
      exact ⟨x, by unfold normalizePath; rw [splitSlash_single hns]; simp [hne', hndot]⟩
    | cons _ _ =>
      obtain ⟨t, ht⟩ := ih (fun s hs => hq s (List.mem_cons_of_mem _ hs))
      exact ⟨x ++ "/" ++ t, by rw [normalizePath_cons_slash t hne hndot hns, ht]⟩

private theorem head_ne_public_of_prefix {q p : FsPath} (hpref : q <+: p) (hp : p.head? ≠ some "public") :
    q.head? ≠ some "public" := by
  rcases hpref with ⟨t, rfl⟩; cases q with | nil => simp | cons _ _ => simpa using hp

private theorem isPublicPath_false_iff_head_ne {p : String} :
    isPublicPath p = false ↔ (normalizePath p).head? ≠ some "public" := by
  unfold isPublicPath; cases normalizePath p with
  | nil => simp
  | cons a tl => by_cases h : a = "public" <;> simp [h]

private theorem walk_fsReadEquiv {e₁ e₂ : FsPath → Option FsEntry} (heq : EntriesReadEquiv e₁ e₂) (xs : List String) :
    ∀ (cur : List String), (∀ s ∈ cur, s ≠ "" ∧ s ≠ "." ∧ '/' ∉ s.toList) →
      (∀ s ∈ xs, s ≠ "" ∧ s ≠ ".." ∧ '/' ∉ s.toList) → (cur ++ xs.filter (· != ".")).head? ≠ some "public" →
      AsmCore.ancestorWalkErrno?.walk { entries := e₁ } cur xs = none →
      AsmCore.ancestorWalkErrno?.walk { entries := e₂ } cur xs = none := by
  induction xs with
  | nil => intro _ _ _ _ _; rfl
  | cons seg rest ih =>
    intro cur hcur hxs hpub hwalk
    obtain ⟨hseg_ne, hseg_ndd, hseg_ns⟩ := hxs seg (List.mem_cons_self ..)
    unfold AsmCore.ancestorWalkErrno?.walk at hwalk ⊢; split at hwalk
    · cases hwalk
    · next hlen =>
      simp only [hlen, ↓reduceIte]
      by_cases hd : seg = "."
      · simp only [hd, beq_self_eq_true, ↓reduceIte] at hwalk ⊢
        have hcat_eq : cur ++ rest.filter (· != ".") = cur ++ ("." :: rest).filter (· != ".") := by simp
        exact ih cur hcur (fun s hs => hxs s (List.mem_cons_of_mem _ hs)) (hcat_eq.symm ▸ (hd ▸ hpub)) hwalk
      · have hd_f : (seg == ".") = false := beq_eq_false_iff_ne.mpr hd
        have hdd_f : (seg == "..") = false := beq_eq_false_iff_ne.mpr hseg_ndd
        simp only [hd_f, hdd_f, Bool.false_eq_true, ↓reduceIte] at hwalk ⊢
        set cur' := cur ++ [seg]
        have hcur' : ∀ s ∈ cur', s ≠ "" ∧ s ≠ "." ∧ '/' ∉ s.toList := by
          intro s hs
          simp only [cur', List.mem_append, List.mem_singleton] at hs
          exact hs.elim (hcur s) (fun h => h ▸ ⟨hseg_ne, hd, hseg_ns⟩)
        have hcat_eq : cur' ++ rest.filter (· != ".") = cur ++ (seg :: rest).filter (· != ".") := by
          simp [cur', hd, List.append_assoc]
        have hpub' : cur'.head? ≠ some "public" := head_ne_public_of_prefix (by rw [← hcat_eq]; exact List.prefix_append _ _) hpub
        obtain ⟨pStr, hpStr⟩ := exists_string_normalizePath cur' hcur'
        have hnp : isPublicPath pStr = false := isPublicPath_false_iff_head_ne.mpr (hpStr.symm ▸ hpub')
        have hdir1 : ({ entries := e₁ } : FsState).getEntry cur' = some .dir := by
          cases hget : ({ entries := e₁ } : FsState).getEntry cur' with
          | none => simp [hget] at hwalk
          | some ent => cases ent with | file _ => simp [hget] at hwalk | dir => rfl
        have hdir2 : ({ entries := e₂ } : FsState).getEntry cur' = some .dir := by
          have h2 := (entriesReadEquiv_files_props heq hnp).2.1 (show ({ entries := e₁ } : FsState).files pStr = some .dir by unfold FsState.files; rwa [hpStr])
          unfold FsState.files at h2; rwa [hpStr] at h2
        change (match ({ entries := e₂ } : FsState).getEntry cur' with
          | some .dir => AsmCore.ancestorWalkErrno?.walk { entries := e₂ } cur' rest
          | some (.file _) => some ENOTDIR | none => some ENOENT) = none
        rw [hdir2]
        exact ih cur' hcur' (fun s hs => hxs s (List.mem_cons_of_mem _ hs)) (hcat_eq.symm ▸ hpub) (by simpa [hdir1] using hwalk)

private theorem ancestorWalkErrno_fsReadEquiv {e₁ e₂ : FsPath → Option FsEntry}
    (heq : EntriesReadEquiv e₁ e₂) {rawPath : String} (hnp : isPublicPath rawPath = false)
    (hndd : hasDotDot rawPath = false) :
    ancestorWalkErrno? { entries := e₁ } rawPath = none ↔ ancestorWalkErrno? { entries := e₂ } rawPath = none := by
  have himp : ∀ {a b : FsPath → Option FsEntry}, EntriesReadEquiv a b →
      ancestorWalkErrno? { entries := a } rawPath = none → ancestorWalkErrno? { entries := b } rawPath = none := by
    intro a b hab h1; unfold ancestorWalkErrno? at h1 ⊢; dsimp only at h1 ⊢
    set segs := (splitSlash rawPath).filter (!·.isEmpty)
    have hndd_mem : ".." ∉ splitSlash rawPath := by
      unfold hasDotDot at hndd; simpa using hndd
    have hsegs_mem : ∀ s ∈ segs, s ≠ "" ∧ s ≠ ".." ∧ '/' ∉ s.toList := fun s hs => by
      rw [List.mem_filter] at hs
      exact ⟨fun h => by subst h; simp at hs, fun h => hndd_mem (h ▸ hs.1),
        splitSlash_go_mem_no_slash rawPath.toList [] (by simp) s hs.1⟩
    have hfilt_pref : (segs.dropLast).filter (· != ".") <+: normalizePath rawPath := by
      have hnorm_eq : normalizePath rawPath = segs.filter (· != ".") := by
        unfold normalizePath; simp only [segs, List.filter_filter]; congr 1; funext s; exact Bool.and_comm _ _
      rw [hnorm_eq]; exact (List.dropLast_prefix segs).filter _
    have hpub_drop : ([] ++ (segs.dropLast).filter (· != ".")).head? ≠ some "public" :=
      head_ne_public_of_prefix (by simpa using hfilt_pref) (isPublicPath_false_iff_head_ne.mp hnp)
    cases hw : AsmCore.ancestorWalkErrno?.walk { entries := a } [] segs.dropLast with
    | some _ => simp [hw] at h1
    | none =>
      rw [walk_fsReadEquiv hab segs.dropLast [] (by simp) (fun s hs => hsegs_mem s (List.dropLast_prefix segs |>.subset hs)) hpub_drop hw]
      rwa [hw] at h1
  exact ⟨himp heq, himp (entriesReadEquiv_symm heq)⟩

private theorem isPublicPath_dir_slash {dirStr : String} (hcomp : ValidComp dirStr) (hnePub : dirStr ≠ "public") (rest : String) :
    isPublicPath (dirStr ++ "/" ++ rest) = false ∧ normalizePath (dirStr ++ "/" ++ rest) ≠ [] := by
  rcases hcomp with ⟨hne, hndot, _, hns, _⟩
  have hne' : (!dirStr.isEmpty && dirStr != ".") = true := by
    have he : dirStr.isEmpty = false := by cases hb : dirStr.isEmpty <;> [rfl; exact absurd (String.isEmpty_iff.mp hb) hne]
    simp [he, hndot]
  have hhd := normalizePath_head_slash dirStr rest hns hne'
  exact ⟨isPublicPath_false_iff_head_ne.mpr (by rw [hhd]; simp [hnePub]), fun h => by rw [h] at hhd; simp at hhd⟩

private theorem isPublicPath_storeDir_eff {dirBytes : List (BitVec 8)} {dirStr : String}
    (hne : dirBytes.isEmpty = false) (hstr : cStringOfBytes dirBytes = dirStr)
    (hcomp : ValidComp dirStr) (hnePub : dirStr ≠ "public") (nameBytes : List (BitVec 8)) :
    isPublicPath (cStringOfBytes (dirEffectivePath dirBytes nameBytes)) = false ∧
    normalizePath (cStringOfBytes (dirEffectivePath dirBytes nameBytes)) ≠ [] := by
  simp only [dirEffectivePath, hne, Bool.false_eq_true, ↓reduceIte, cStringOfBytes_pathBytes, hstr]
  exact isPublicPath_dir_slash hcomp hnePub _

private theorem dirValidRead_dirGetOpt_fsReadEquiv {e₁ e₂ : FsPath → Option FsEntry}
    (heq : EntriesReadEquiv e₁ e₂) {dirBytes nameBytes : List (BitVec 8)} (ch : DirChanges)
    (hnp : isPublicPath (cStringOfBytes (dirEffectivePath dirBytes nameBytes)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath dirBytes nameBytes)) ≠ []) :
    (DirValidRead e₁ dirBytes ch nameBytes ↔ DirValidRead e₂ dirBytes ch nameBytes) ∧
    dirGetOpt e₁ dirBytes ch nameBytes = dirGetOpt e₂ dirBytes ch nameBytes := by
  unfold DirValidRead dirGetOpt; cases dirLookup ch nameBytes with
  | some _ => exact ⟨Iff.rfl, rfl⟩
  | none =>
    have hp := entriesReadEquiv_props heq hnp.1 hnp.2
    refine ⟨?_, hp.2.2⟩
    constructor
    · rintro ⟨a1, a2, a3, a4, a5, a6⟩
      exact ⟨a1, a2, a3, a4, hp.1.mp a5, (ancestorWalkErrno_fsReadEquiv heq hnp.1 a4.2.2.1).mp a6⟩
    · rintro ⟨a1, a2, a3, a4, a5, a6⟩
      exact ⟨a1, a2, a3, a4, hp.1.mpr a5, (ancestorWalkErrno_fsReadEquiv heq hnp.1 a4.2.2.1).mpr a6⟩

private theorem ext_dirValidRead_dirGetOpt_fsReadEquiv {e₁ e₂ : FsPath → Option FsEntry}
    (heq : EntriesReadEquiv e₁ e₂) {dirBytes nameBytes : List (BitVec 8)} (ch : DirChanges)
    (hnp : isPublicPath (cStringOfBytes (dirEffectivePath dirBytes nameBytes)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath dirBytes nameBytes)) ≠ []) :
    (ExtDepsStoresLayout.DirValidRead e₁ dirBytes ch nameBytes ↔ ExtDepsStoresLayout.DirValidRead e₂ dirBytes ch nameBytes) ∧
    ExtDepsStoresLayout.dirGetOpt e₁ dirBytes ch nameBytes = ExtDepsStoresLayout.dirGetOpt e₂ dirBytes ch nameBytes := by
  unfold ExtDepsStoresLayout.DirValidRead ExtDepsStoresLayout.dirGetOpt
  cases ExtDepsStoresLayout.dirLookup ch nameBytes with
  | some _ => exact ⟨Iff.rfl, rfl⟩
  | none =>
    have hp := entriesReadEquiv_props heq hnp.1 hnp.2
    have hde : ExtDepsStoresLayout.dirEffectivePath dirBytes nameBytes = dirEffectivePath dirBytes nameBytes := rfl
    refine ⟨?_, by simp only [hde]; exact hp.2.2⟩
    simp only [hde]
    constructor
    · rintro ⟨a1, a2, a3, a4, a5, a6⟩
      exact ⟨a1, a2, a3, a4, hp.1.mp a5, (ancestorWalkErrno_fsReadEquiv heq hnp.1 a4.2.2.1).mp a6⟩
    · rintro ⟨a1, a2, a3, a4, a5, a6⟩
      exact ⟨a1, a2, a3, a4, hp.1.mpr a5, (ancestorWalkErrno_fsReadEquiv heq hnp.1 a4.2.2.1).mpr a6⟩

private theorem isPublicPath_static_root :
    (isPublicPath (cStringOfBytes (dirEffectivePath [] addressFileBytes)) = false ∧ normalizePath (cStringOfBytes (dirEffectivePath [] addressFileBytes)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath [] idKeyPairFileBytes)) = false ∧ normalizePath (cStringOfBytes (dirEffectivePath [] idKeyPairFileBytes)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath [] regIdFileBytes)) = false ∧ normalizePath (cStringOfBytes (dirEffectivePath [] regIdFileBytes)) ≠ []) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [dirEffectivePath, List.isEmpty_nil, ↓reduceIte, cStringOfBytes_static] <;> decide

private theorem isPublicPath_nonPub_dirs (nm : List (BitVec 8)) :
    (isPublicPath (cStringOfBytes (dirEffectivePath identitiesDirBytes nm)) = false ∧ normalizePath (cStringOfBytes (dirEffectivePath identitiesDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath sessionsDirBytes nm)) = false ∧ normalizePath (cStringOfBytes (dirEffectivePath sessionsDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath signedPreKeysDirBytes nm)) = false ∧ normalizePath (cStringOfBytes (dirEffectivePath signedPreKeysDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath oneTimePreKeysDirBytes nm)) = false ∧ normalizePath (cStringOfBytes (dirEffectivePath oneTimePreKeysDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath oneTimeKyberDirBytes nm)) = false ∧ normalizePath (cStringOfBytes (dirEffectivePath oneTimeKyberDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath lastResortKyberDirBytes nm)) = false ∧ normalizePath (cStringOfBytes (dirEffectivePath lastResortKyberDirBytes nm)) ≠ []) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := validComp_storeDirs
  exact ⟨isPublicPath_storeDir_eff (by decide) cStringOfBytes_static.2.2.2.2.1 h1 (by decide) nm,
    isPublicPath_storeDir_eff (by decide) cStringOfBytes_static.2.2.2.2.2.1 h2 (by decide) nm,
    isPublicPath_storeDir_eff (by decide) cStringOfBytes_static.2.2.2.2.2.2.1 h3 (by decide) nm,
    isPublicPath_storeDir_eff (by decide) cStringOfBytes_static.2.2.2.2.2.2.2.1 h4 (by decide) nm,
    isPublicPath_storeDir_eff (by decide) cStringOfBytes_static.2.2.2.2.2.2.2.2.1 h5 (by decide) nm,
    isPublicPath_storeDir_eff (by decide) cStringOfBytes_static.2.2.2.2.2.2.2.2.2.1 h6 (by decide) nm⟩

private theorem isPublicPath_ext_static_root :
    (isPublicPath (cStringOfBytes (dirEffectivePath [] ExtDepsStoresLayout.idKeyPairFileBytes)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath [] ExtDepsStoresLayout.idKeyPairFileBytes)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath [] ExtDepsStoresLayout.regIdFileBytes)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath [] ExtDepsStoresLayout.regIdFileBytes)) ≠ []) :=
  ⟨isPublicPath_static_root.2.1, isPublicPath_static_root.2.2⟩

private theorem isPublicPath_ext_nonPub_dirs (nm : List (BitVec 8)) :
    (isPublicPath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.identitiesDirBytes nm)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.identitiesDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.sessionsDirBytes nm)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.sessionsDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.signedPreKeysDirBytes nm)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.signedPreKeysDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.oneTimePreKeysDirBytes nm)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.oneTimePreKeysDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.oneTimeKyberDirBytes nm)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.oneTimeKyberDirBytes nm)) ≠ []) ∧
    (isPublicPath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.lastResortKyberDirBytes nm)) = false ∧
      normalizePath (cStringOfBytes (dirEffectivePath ExtDepsStoresLayout.lastResortKyberDirBytes nm)) ≠ []) :=
  isPublicPath_nonPub_dirs nm

private theorem evalStores_fsReadEquiv {e₁ e₂ : FsPath → Option FsEntry} (heq : EntriesReadEquiv e₁ e₂) :
    (∀ sdec ch n d, evalLoadSession sdec e₁ ch n d = evalLoadSession sdec e₂ ch n d) ∧
    (∀ ch n, evalPeerIdentity e₁ ch n = evalPeerIdentity e₂ ch n) ∧
    (∀ ch, evalGetIdentityKeyPair e₁ ch = evalGetIdentityKeyPair e₂ ch) ∧
    (∀ ch, evalGetLocalRegId e₁ ch = evalGetLocalRegId e₂ ch) ∧
    (∀ ch id, evalGetSignedPreKey e₁ ch id = evalGetSignedPreKey e₂ ch id) ∧
    (∀ ch id, evalGetPreKey e₁ ch id = evalGetPreKey e₂ ch id) ∧
    (∀ chOt chLr id, evalGetKyberPreKey e₁ chOt chLr id = evalGetKyberPreKey e₂ chOt chLr id) ∧
    (∀ chOt chLr id sid bk, evalMarkKyberUsed e₁ chOt chLr id sid bk = evalMarkKyberUsed e₂ chOt chLr id sid bk) ∧
    (∀ ch, resolveOwnAddress? e₁ ch = resolveOwnAddress? e₂ ch) := by
  refine ⟨fun sdec ch n d => by unfold evalLoadSession; rw [(ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs _).2.1).2],
    fun ch n => by unfold evalPeerIdentity; rw [(ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs _).1).2],
    fun ch => by unfold evalGetIdentityKeyPair; rw [(ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch isPublicPath_ext_static_root.1).2],
    fun ch => by unfold evalGetLocalRegId; rw [(ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch isPublicPath_ext_static_root.2).2],
    fun ch id => by unfold evalGetSignedPreKey; rw [(ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs _).2.2.1).2],
    fun ch id => by unfold evalGetPreKey; rw [(ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs _).2.2.2.1).2],
    fun chOt chLr id => by unfold evalGetKyberPreKey; dsimp only; rw [(ext_dirValidRead_dirGetOpt_fsReadEquiv heq chOt (isPublicPath_ext_nonPub_dirs _).2.2.2.2.1).2, (ext_dirValidRead_dirGetOpt_fsReadEquiv heq chLr (isPublicPath_ext_nonPub_dirs _).2.2.2.2.2).2],
    fun chOt chLr id sid bk => by unfold evalMarkKyberUsed; dsimp only; simp only [(ext_dirValidRead_dirGetOpt_fsReadEquiv heq chOt (isPublicPath_ext_nonPub_dirs _).2.2.2.2.1).2, (ext_dirValidRead_dirGetOpt_fsReadEquiv heq chLr (isPublicPath_ext_nonPub_dirs _).2.2.2.2.2).2],
    fun ch => by unfold resolveOwnAddress?; rw [(dirValidRead_dirGetOpt_fsReadEquiv heq ch isPublicPath_static_root.1).2]⟩

private theorem bundle_fsReadEquiv {e₁ e₂ : FsPath → Option FsEntry} (heq : EntriesReadEquiv e₁ e₂) :
    (BundleAllValidRead e₁ (bytesOfString bundleDir) ↔ BundleAllValidRead e₂ (bytesOfString bundleDir)) ∧
    (∀ rDev, readBundleData? e₁ (bytesOfString bundleDir) rDev = readBundleData? e₂ (bytesOfString bundleDir) rDev) := by
  have hfile (nm : List (BitVec 8)) :
      (BundleFileValidRead e₁ (bytesOfString bundleDir) nm ↔ BundleFileValidRead e₂ (bytesOfString bundleDir) nm) ∧
      bundleReadFileOpt e₁ (bytesOfString bundleDir) nm = bundleReadFileOpt e₂ (bytesOfString bundleDir) nm := by
    have hnp : isPublicPath (cStringOfBytes (pathBytes (bytesOfString bundleDir) nm)) = false ∧
        normalizePath (cStringOfBytes (pathBytes (bytesOfString bundleDir) nm)) ≠ [] := by
      rw [cStringOfBytes_pathBytes, show cStringOfBytes (bytesOfString bundleDir) = "bundle" by decide]
      exact isPublicPath_dir_slash validComp_storeDirs.2.2.2.2.2.2 (by decide) _
    have hp := entriesReadEquiv_props heq hnp.1 hnp.2
    refine ⟨?_, by unfold bundleReadFileOpt; exact hp.2.2⟩
    unfold BundleFileValidRead
    constructor
    · rintro ⟨a1, a2, a3, a4, a5, a6⟩
      exact ⟨a1, a2, a3, a4, hp.1.mp a5, (ancestorWalkErrno_fsReadEquiv heq hnp.1 a4.2.2.1).mp a6⟩
    · rintro ⟨a1, a2, a3, a4, a5, a6⟩
      exact ⟨a1, a2, a3, a4, hp.1.mpr a5, (ancestorWalkErrno_fsReadEquiv heq hnp.1 a4.2.2.1).mpr a6⟩
  exact ⟨by unfold BundleAllValidRead; simp only [(hfile idKeyFileBytes).1, (hfile regIdFileBytes).1, (hfile spkFileBytes).1, (hfile kpkFileBytes).1, (hfile opkFileBytes).1],
         fun rDev => by unfold readBundleData?; simp only [(hfile idKeyFileBytes).2, (hfile regIdFileBytes).2, (hfile spkFileBytes).2, (hfile kpkFileBytes).2, (hfile opkFileBytes).2]⟩

private theorem hrm_fsReadEquiv {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {e₁ e₂ : FsPath → Option FsEntry} (heq : EntriesReadEquiv e₁ e₂) :
    (∀ rN rD lN lD c1 c2 c3 b tp,
      (handshakeInitDom realCrypto.F realPqxdhPrims.K pops sops e₁ rN rD lN lD c1 c2 c3 b tp ↔
        handshakeInitDom realCrypto.F realPqxdhPrims.K pops sops e₂ rN rD lN lD c1 c2 c3 b tp) ∧
      handshakeInitEval realCrypto.F realPqxdhPrims.K pops sops e₁ rN rD lN lD c1 c2 c3 b tp =
        handshakeInitEval realCrypto.F realPqxdhPrims.K pops sops e₂ rN rD lN lD c1 c2 c3 b tp) ∧
    (∀ pt rN rD lN lD c1 c2 c3 tp,
      (ratchetEncFullDom realCrypto.F realPqxdhPrims.K pops sops e₁ pt rN rD lN lD c1 c2 c3 tp ↔
        ratchetEncFullDom realCrypto.F realPqxdhPrims.K pops sops e₂ pt rN rD lN lD c1 c2 c3 tp) ∧
      ratchetEncEval realCrypto.F realPqxdhPrims.K pops sops e₁ pt rN rD lN lD c1 c2 c3 tp =
        ratchetEncEval realCrypto.F realPqxdhPrims.K pops sops e₂ pt rN rD lN lD c1 c2 c3 tp) ∧
    (∀ sm rN rD lN lD c1 c2 c3 tp,
      (ratchetDecSignalDom realCrypto.F realPqxdhPrims.K pops sops e₁ sm rN rD lN lD c1 c2 c3 tp ↔
        ratchetDecSignalDom realCrypto.F realPqxdhPrims.K pops sops e₂ sm rN rD lN lD c1 c2 c3 tp) ∧
      ratchetDecSignalEval realCrypto.F realPqxdhPrims.K pops sops e₁ sm rN rD lN lD c1 c2 c3 tp =
        ratchetDecSignalEval realCrypto.F realPqxdhPrims.K pops sops e₂ sm rN rD lN lD c1 c2 c3 tp) ∧
    (∀ pm rN rD lN lD c1 c2 c3 c4 c5 c6 c7 tp,
      (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops e₁ pm rN rD lN lD c1 c2 c3 c4 c5 c6 c7 tp ↔
        handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops e₂ pm rN rD lN lD c1 c2 c3 c4 c5 c6 c7 tp) ∧
      handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops e₁ pm rN rD lN lD c1 c2 c3 c4 c5 c6 c7 tp =
        handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops e₂ pm rN rD lN lD c1 c2 c3 c4 c5 c6 c7 tp) := by
  obtain ⟨hLoad, hPeer, hIdKp, hReg, hSpk, hOpk, hKpk, hMark, _⟩ := evalStores_fsReadEquiv heq
  have hd_idKp := fun ch => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch isPublicPath_ext_static_root.1).1
  have hd_reg := fun ch => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch isPublicPath_ext_static_root.2).1
  have hd_peer_v := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).1).1
  have hd_sess_v := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).2.1).1
  have hd_sess_g := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).2.1).2
  have hd_spk_v := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).2.2.1).1
  have hd_spk_g := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).2.2.1).2
  have hd_opk_v := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).2.2.2.1).1
  have hd_kot_v := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).2.2.2.2.1).1
  have hd_kot_g := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).2.2.2.2.1).2
  have hd_klr_v := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).2.2.2.2.2).1
  have hd_klr_g := fun ch nm => (ext_dirValidRead_dirGetOpt_fsReadEquiv heq ch (isPublicPath_ext_nonPub_dirs nm).2.2.2.2.2).2
  refine ⟨fun _ _ _ _ _ _ _ _ _ => ⟨by unfold handshakeInitDom; simp only [hd_idKp, hd_reg, hd_peer_v, hd_sess_v, hd_sess_g, hLoad, hIdKp, hReg],
                                     by unfold handshakeInitEval; simp only [hPeer, hLoad, hIdKp, hReg]⟩,
    fun _ _ _ _ _ _ _ _ _ => ⟨by unfold ratchetEncFullDom ratchetEncDom; simp only [hd_sess_v, hd_peer_v, hd_sess_g, hLoad],
                              by unfold ratchetEncEval ratchetEncFinish; simp only [hLoad, hPeer]⟩,
    fun _ _ _ _ _ _ _ _ _ => ⟨by unfold ratchetDecSignalDom; simp only [hd_sess_v, hd_peer_v, hd_sess_g, hLoad],
                              by unfold ratchetDecSignalEval; simp only [hLoad, hPeer]⟩,
    fun pm rN _ lN _ c1 c2 c3 c4 c5 c6 _ _ => ?_⟩
  have hproc : ∀ curr, handshakeProcessPrekeyEval pops e₁ pm rN lN c1 c2 c3 c4 c5 c6 curr =
      handshakeProcessPrekeyEval pops e₂ pm rN lN c1 c2 c3 c4 c5 c6 curr := fun curr => by
    unfold handshakeProcessPrekeyEval; simp only [hPeer, hSpk, hKpk, hOpk, hIdKp, hReg]
  exact ⟨by unfold handshakeDecPrekeyDom ExtDepsStoresLayout.SpkFileBounded
            simp only [hd_sess_v, hd_peer_v, hd_idKp, hd_reg, hd_spk_v, hd_spk_g, hd_opk_v, hd_kot_v, hd_kot_g, hd_klr_v, hd_klr_g, hd_sess_g, hLoad, hproc, hKpk, hIdKp, hSpk, hOpk],
         by unfold handshakeDecPrekeyEval; simp only [hLoad, hproc, hMark]⟩

private theorem cliRunEval_empty_st_invariants {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    (entries : FsPath → Option FsEntry) (call : CliCallVal) (input tape : List (BitVec 8))
    {st' : StoresState} {out : List (BitVec 8)}
    (hok : cliRunEval (concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack)
      entries call {} input tape = .ok (st', out)) :
    st'.identityOwn = [] ∧ st'.signed = [] ∧ st'.pubDir = [] := by
  cases call with
  | keygen _ _ _ => simp [cliRunEval] at hok
  | init rN rD bDir =>
    unfold cliRunEval concreteHrmModelOps at hok; dsimp only at hok
    cases hres : resolveOwnAddress? entries [] with | none => simp [hres] at hok | some lAddr =>
      simp only [hres] at hok; cases hbd : readBundleData? entries bDir rD with | none => simp [hbd] at hok | some bd =>
        simp only [hbd] at hok
        cases he : handshakeInitEval realCrypto.F realPqxdhPrims.K pops sops entries rN rD lAddr.1 lAddr.2 [] [] [] bd tape with
        | panic => simp [he] at hok | err => simp [he] at hok
        | ok res =>
          rcases res with ⟨c1, c2, c3⟩; simp only [he, HrmEval.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, _⟩
          refine ⟨?_, rfl, rfl⟩; dsimp only [handshakeInitEval] at he; revert he; repeat' split
          all_goals intro he; cases he
          all_goals rfl
  | send rN rD =>
    unfold cliRunEval concreteHrmModelOps at hok; dsimp only at hok
    cases hres : resolveOwnAddress? entries [] with | none => simp [hres] at hok | some lAddr =>
      simp only [hres] at hok
      cases he : ratchetEncEval realCrypto.F realPqxdhPrims.K pops sops entries input rN rD lAddr.1 lAddr.2 [] [] [] tape with
      | panic => simp [he] at hok | err => simp [he] at hok
      | ok res =>
        rcases res with ⟨cm, c1, c2, c3⟩; simp only [he, HrmEval.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, _⟩
        refine ⟨?_, rfl, rfl⟩; dsimp only [ratchetEncEval, ratchetEncFinish] at he; revert he; repeat' split
        all_goals intro he; cases he
        all_goals rfl
  | recv rN rD =>
    have hok0 := hok; unfold cliRunEval concreteHrmModelOps at hok; dsimp only at hok
    cases hres : resolveOwnAddress? entries [] with | none => simp [hres] at hok | some lAddr =>
      simp only [hres] at hok
      cases input with | nil => simp at hok | cons b body =>
        by_cases hb2 : b = 2#8
        · subst hb2; cases htf : SignalMessage.tryFrom protoSignalCodec body with | error _ => simp [htf] at hok | ok sm =>
            simp only [htf] at hok
            cases he : ratchetDecSignalEval realCrypto.F realPqxdhPrims.K pops sops entries sm rN rD lAddr.1 lAddr.2 [] [] [] tape with
            | panic => simp [he] at hok | err => simp [he] at hok
            | ok res =>
              rcases res with ⟨pt, c1, c2, c3⟩; simp only [he, HrmEval.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, _⟩
              refine ⟨?_, rfl, rfl⟩; dsimp only [ratchetDecSignalEval] at he; revert he; repeat' split
              all_goals intro he; cases he
              all_goals rfl
        · by_cases hb3 : b = 3#8
          · subst hb3; cases hp : pksmParse body with | none => simp [hp] at hok | some pm =>
              simp only [hp] at hok
              cases he : handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops entries pm rN rD lAddr.1 lAddr.2 [] [] [] [] [] [] [] tape with
              | panic => simp [he] at hok | err => simp [he] at hok
              | ok res =>
                rcases res with ⟨pt, c1, c2, c3, c4, c5, c6⟩; simp only [he, HrmEval.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, _⟩
                refine ⟨?_, rfl, rfl⟩; dsimp only [handshakeDecPrekeyEval] at he; revert he; repeat' split
                all_goals intro he; cases he
                all_goals rfl
          · rw [(cliRun_recv_other_eq (concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack)
              entries rN lAddr.1 rD lAddr.2 (b :: body) tape hres
              (fun h => hb2 (Option.some.inj h)) (fun h => hb3 (Option.some.inj h))).2] at hok0
            cases hok0

private theorem entriesReadEquiv_update_nonPub {e₁ e₂ : FsPath → Option FsEntry}
    (heq : EntriesReadEquiv e₁ e₂) {q : FsPath} (hq : q.head? ≠ some "public") (v : List (BitVec 8)) :
    EntriesReadEquiv (AtomSep.updateFsEntries e₁ q (some (.file v))) (AtomSep.updateFsEntries e₂ q (some (.file v))) ∧
    (∀ p, isPublicPath p = true →
      ({ entries := AtomSep.updateFsEntries e₁ q (some (.file v)) } : FsState).files p = ({ entries := e₁ } : FsState).files p ∧
      ({ entries := AtomSep.updateFsEntries e₂ q (some (.file v)) } : FsState).files p = ({ entries := e₂ } : FsState).files p) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hnp hbk; unfold FsState.files FsState.getEntry
    cases hn : normalizePath p with | nil => rfl | cons hd tl =>
      dsimp only [List.isEmpty]; by_cases hpq : hd :: tl = q
      · simp only [AtomSep.updateFsEntries, beq_iff_eq.mpr hpq, ↓reduceIte]
      · rw [AtomSep.updateFsEntries_ne _ _ hpq, AtomSep.updateFsEntries_ne _ _ hpq]
        have h1 := heq.1 p hnp hbk; unfold FsState.files FsState.getEntry at h1; simpa [hn] using h1
  · intro i
    have hbk_ne : normalizePath (baseKeysFile i) ≠ [] := by
      have hhd := normalizePath_head_slash "last-resort-kyber-pre-keys" (toString i.toNat ++ ".base-keys") (by decide) (by decide)
      have hstr : baseKeysFile i = "last-resort-kyber-pre-keys" ++ "/" ++ (toString i.toNat ++ ".base-keys") := by unfold baseKeysFile; simp [String.append_assoc]
      intro h; rw [hstr] at h; rw [h] at hhd; simp at hhd
    rw [fsState_files_of_ne_nil _ hbk_ne, fsState_files_of_ne_nil _ hbk_ne]
    by_cases hpq : normalizePath (baseKeysFile i) = q
    · rw [hpq]; left; simp [AtomSep.updateFsEntries]
    · rw [AtomSep.updateFsEntries_ne _ _ hpq, AtomSep.updateFsEntries_ne _ _ hpq]
      have h2 := heq.2 i; rwa [fsState_files_of_ne_nil _ hbk_ne, fsState_files_of_ne_nil _ hbk_ne] at h2
  · intro p hp
    have hp_hd : (normalizePath p).head? = some "public" := by
      by_contra hne; exact Bool.false_ne_true ((isPublicPath_false_iff_head_ne.mpr hne).symm.trans hp)
    have hpq : normalizePath p ≠ q := fun h => hq (h ▸ hp_hd)
    unfold FsState.files FsState.getEntry
    cases hn : normalizePath p with
    | nil => exact ⟨rfl, rfl⟩
    | cons hd tl => rw [hn] at hpq; exact ⟨AtomSep.updateFsEntries_ne _ _ hpq, AtomSep.updateFsEntries_ne _ _ hpq⟩

private theorem commitDir_fsReadEquiv {dirBytes : List (BitVec 8)} {dirStr : String}
    (hne : dirBytes.isEmpty = false) (hstr : cStringOfBytes dirBytes = dirStr)
    (hcomp : ValidComp dirStr) (hnePub : dirStr ≠ "public") (ch : DirChanges) :
    ∀ {e₁ e₂ : FsPath → Option FsEntry}, EntriesReadEquiv e₁ e₂ → CommitDirValid dirBytes e₁ ch →
      CommitDirValid dirBytes e₂ ch ∧
      EntriesReadEquiv (commitDirChanges dirBytes e₁ ch) (commitDirChanges dirBytes e₂ ch) ∧
      (∀ p, isPublicPath p = true →
        ({ entries := commitDirChanges dirBytes e₁ ch } : FsState).files p = ({ entries := e₁ } : FsState).files p ∧
        ({ entries := commitDirChanges dirBytes e₂ ch } : FsState).files p = ({ entries := e₂ } : FsState).files p) := by
  induction ch with
  | nil => intro _ _ heq _; exact ⟨trivial, heq, fun _ _ => ⟨rfl, rfl⟩⟩
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩; intro e₁ e₂ heq ⟨h1, hrest⟩
    have hnp := isPublicPath_storeDir_eff hne hstr hcomp hnePub k
    have h1' : CommitEntryValid e₂ dirBytes k v := by
      unfold CommitEntryValid at h1 ⊢; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
      exact ⟨a1, a2, a3, a4, a5, a6, a7, (entriesReadEquiv_props heq hnp.1 hnp.2).1.mp a8, (ancestorWalkErrno_fsReadEquiv heq hnp.1 a7.2.2.1).mp a9⟩
    obtain ⟨heq', hpub_step⟩ := entriesReadEquiv_update_nonPub heq (isPublicPath_false_iff_head_ne.mp hnp.1) v
    obtain ⟨hrest', heq_fin, hpub_rest⟩ := ih heq' hrest
    exact ⟨⟨h1', hrest'⟩, heq_fin, fun p hp => ⟨(hpub_rest p hp).1.trans (hpub_step p hp).1, (hpub_rest p hp).2.trans (hpub_step p hp).2⟩⟩

private theorem commitStores_fsReadEquiv {e₁ e₂ : FsPath → Option FsEntry} {st' : StoresState}
    (heq : EntriesReadEquiv e₁ e₂) (hinv : st'.identityOwn = [] ∧ st'.signed = [] ∧ st'.pubDir = [])
    (hcv : CommitStoresValid e₁ st') :
    CommitStoresValid e₂ st' ∧ EntriesReadEquiv (commitStoresEntries e₁ st') (commitStoresEntries e₂ st') ∧
    (∀ p, isPublicPath p = true →
      ({ entries := commitStoresEntries e₁ st' } : FsState).files p = ({ entries := e₁ } : FsState).files p ∧
      ({ entries := commitStoresEntries e₂ st' } : FsState).files p = ({ entries := e₂ } : FsState).files p) := by
  obtain ⟨hown, hsgn, hpub⟩ := hinv; obtain ⟨h1, h2, _, h4, h5, h6, _⟩ := validComp_storeDirs
  unfold CommitStoresValid at hcv ⊢; unfold commitStoresEntries; rw [hown, hsgn, hpub] at hcv ⊢
  simp only [commitDirChanges, CommitDirValid, true_and, and_true] at hcv ⊢
  obtain ⟨htot, hvPeers, hvKot, hvKlr, hvOpk, hvSess⟩ := hcv
  obtain ⟨hvP2, heq1, hp1⟩ := commitDir_fsReadEquiv (by decide) cStringOfBytes_static.2.2.2.2.1 h1 (by decide) st'.identityPeers heq hvPeers
  obtain ⟨hvKot2, heq2, hp2⟩ := commitDir_fsReadEquiv (by decide) cStringOfBytes_static.2.2.2.2.2.2.2.2.1 h5 (by decide) st'.kyberOneTime heq1 hvKot
  obtain ⟨hvKlr2, heq3, hp3⟩ := commitDir_fsReadEquiv (by decide) cStringOfBytes_static.2.2.2.2.2.2.2.2.2.1 h6 (by decide) st'.kyberLastResort heq2 hvKlr
  obtain ⟨hvOpk2, heq4, hp4⟩ := commitDir_fsReadEquiv (by decide) cStringOfBytes_static.2.2.2.2.2.2.2.1 h4 (by decide) st'.oneTime heq3 hvOpk
  obtain ⟨hvSess2, heq5, hp5⟩ := commitDir_fsReadEquiv (by decide) cStringOfBytes_static.2.2.2.2.2.1 h2 (by decide) st'.sessions heq4 hvSess
  exact ⟨⟨htot, hvP2, hvKot2, hvKlr2, hvOpk2, hvSess2⟩, heq5, fun p hp =>
    ⟨(hp5 p hp).1.trans ((hp4 p hp).1.trans ((hp3 p hp).1.trans ((hp2 p hp).1.trans (hp1 p hp).1))),
     (hp5 p hp).2.trans ((hp4 p hp).2.trans ((hp3 p hp).2.trans ((hp2 p hp).2.trans (hp1 p hp).2)))⟩⟩

private theorem outcomeDirReadEquiv_exited {fs₁ fs₂ fs₁' fs₂' : FsState} (c : Nat) (out : List (BitVec 8))
    (heq : EntriesReadEquiv fs₁'.entries fs₂'.entries)
    (hpub : ∀ p, isPublicPath p = true → fs₁'.files p = fs₁.files p ∧ fs₂'.files p = fs₂.files p) :
    OutcomeDirReadEquiv (fsView fs₁) (fsView fs₂) (.exited c out (fsView fs₁')) (.exited c out (fsView fs₂')) := by
  refine ⟨rfl, rfl, ⟨fun p hnp hbk => by unfold fsView; have h1 : fs₁'.files p = fs₂'.files p := heq.1 p hnp hbk; rw [h1], fun i => ?_⟩,
    fun p hp => by obtain ⟨h1, h2⟩ := hpub p hp; unfold fsView; rw [h1, h2]; exact ⟨rfl, rfl⟩⟩
  unfold fsView; split
  · rfl
  · rcases heq.2 i with h | ⟨h1, h2⟩
    · change (match fs₁'.files (baseKeysFile i) with | some (.file bs) => some bs | _ => none).getD [] =
          (match fs₂'.files (baseKeysFile i) with | some (.file bs) => some bs | _ => none).getD []
      rw [show fs₁'.files (baseKeysFile i) = fs₂'.files (baseKeysFile i) from h]
    · change (match fs₁'.files (baseKeysFile i) with | some (.file bs) => some bs | _ => none).getD [] =
          (match fs₂'.files (baseKeysFile i) with | some (.file bs) => some bs | _ => none).getD []
      have h1' : fs₁'.files (baseKeysFile i) = none ∨ fs₁'.files (baseKeysFile i) = some (.file []) := h1
      have h2' : fs₂'.files (baseKeysFile i) = none ∨ fs₂'.files (baseKeysFile i) = some (.file []) := h2
      rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2' <;> simp [h1', h2']

theorem cliExec_fsReadEquiv_transfer {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {cmd : Cmd} {fs₁ fs₂ : FsState} {coins origStdin : List (BitVec 8)}
    (hcmd : (∃ peer, cmd = .init peer bundleDir) ∨ (∃ peer, cmd = .send peer) ∨ (∃ peer, cmd = .recv peer))
    (heq : FsReadEquiv fs₁ fs₂)
    (hpre : cliExecPre
      (cliRunDom (concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack))
      (cliRunEval (concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack))
      cmd fs₁.entries coins origStdin) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs₂.entries coins origStdin ∧
    OutcomeDirReadEquiv (fsView fs₁) (fsView fs₂)
      (cliExecEval (cliRunEval hops) cmd fs₁ coins origStdin)
      (cliExecEval (cliRunEval hops) cmd fs₂ coins origStdin) := by
  intro hops
  have heqE : EntriesReadEquiv fs₁.entries fs₂.entries := heq
  have hrun_eq (pn : List (BitVec 8)) (pd : BitVec 8) :
      (cliRunDom hops fs₁.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins ↔
        cliRunDom hops fs₂.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins) ∧
      cliRunEval hops fs₁.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins =
        cliRunEval hops fs₂.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins := by
    have haddr_dvr := (dirValidRead_dirGetOpt_fsReadEquiv heqE [] isPublicPath_static_root.1).1
    have hres_eq := (evalStores_fsReadEquiv heqE).2.2.2.2.2.2.2.2 []
    obtain ⟨hInit, hEnc, hDecS, hDecP⟩ := hrm_fsReadEquiv (pops := pops) (sops := sops) heqE
    obtain ⟨hbDom, hbEval⟩ := bundle_fsReadEquiv heqE
    rcases hcmd with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · dsimp only [cmdToCallVal, cmdEffInput]; unfold cliRunDom cliRunEval hops concreteHrmModelOps; dsimp only; rw [hres_eq]
      cases resolveOwnAddress? fs₂.entries [] with
      | none => exact ⟨by simp only [haddr_dvr], rfl⟩
      | some lAddr =>
        rcases lAddr with ⟨lName, lDev⟩; constructor
        · simp only [haddr_dvr, hbDom, hbEval]
          exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun b => imp_congr_right fun _ => (hInit pn pd lName lDev [] [] [] b coins).1
        · rw [hbEval]; cases readBundleData? fs₂.entries (bytesOfString bundleDir) pd with | none => rfl | some b => dsimp only; rw [(hInit pn pd lName lDev [] [] [] b coins).2]
    · dsimp only [cmdToCallVal, cmdEffInput]; unfold cliRunDom cliRunEval hops concreteHrmModelOps; dsimp only; rw [hres_eq]
      cases resolveOwnAddress? fs₂.entries [] with
      | none => exact ⟨by simp only [haddr_dvr], rfl⟩
      | some lAddr => rcases lAddr with ⟨lName, lDev⟩; obtain ⟨h1, h2⟩ := hEnc origStdin pn pd lName lDev [] [] [] coins; exact ⟨by simp only [haddr_dvr, h1, h2], by dsimp only; rw [h2]⟩
    · dsimp only [cmdToCallVal, cmdEffInput]
      cases hres2 : resolveOwnAddress? fs₂.entries [] with
      | none => unfold cliRunDom cliRunEval hops concreteHrmModelOps; dsimp only; rw [hres_eq, hres2]; exact ⟨by simp only [haddr_dvr], rfl⟩
      | some lAddr =>
        rcases lAddr with ⟨lName, lDev⟩; have hres1 := hres_eq.trans hres2
        cases origStdin with
        | nil => unfold cliRunDom cliRunEval hops concreteHrmModelOps; dsimp only; rw [hres1, hres2]; exact ⟨by simp only [haddr_dvr], rfl⟩
        | cons b body =>
          by_cases hb2 : b = 2#8
          · subst hb2
            obtain ⟨hd1, he1⟩ := cliRun_recv_2 hops fs₁.entries pn lName pd lDev body coins hres1
            obtain ⟨hd2, he2⟩ := cliRun_recv_2 hops fs₂.entries pn lName pd lDev body coins hres2
            rw [hd1, hd2, he1, he2]; dsimp only [hops, concreteHrmModelOps]
            exact ⟨by simp only [haddr_dvr]; exact and_congr_right fun _ => forall_congr' fun sm => imp_congr_right fun _ => (hDecS sm pn pd lName lDev [] [] [] coins).1,
                   by cases SignalMessage.tryFrom protoSignalCodec body with | error _ => rfl | ok sm => dsimp only; rw [(hDecS sm pn pd lName lDev [] [] [] coins).2]⟩
          · by_cases hb3 : b = 3#8
            · subst hb3
              obtain ⟨hd1, he1⟩ := cliRun_recv_3 hops fs₁.entries pn lName pd lDev body coins hres1
              obtain ⟨hd2, he2⟩ := cliRun_recv_3 hops fs₂.entries pn lName pd lDev body coins hres2
              rw [hd1, hd2, he1, he2]; dsimp only [hops, concreteHrmModelOps]
              exact ⟨by simp only [haddr_dvr]; exact and_congr_right fun _ => forall_congr' fun pm => imp_congr_right fun _ => (hDecP pm pn pd lName lDev [] [] [] [] [] [] [] coins).1,
                     by cases pksmParse body with | none => rfl | some pm => dsimp only; rw [(hDecP pm pn pd lName lDev [] [] [] [] [] [] [] coins).2]⟩
            · obtain ⟨hd1, he1⟩ := cliRun_recv_other_eq hops fs₁.entries pn lName pd lDev (b :: body) coins hres1 (fun h => hb2 (Option.some.inj h)) (fun h => hb3 (Option.some.inj h))
              obtain ⟨hd2, he2⟩ := cliRun_recv_other_eq hops fs₂.entries pn lName pd lDev (b :: body) coins hres2 (fun h => hb2 (Option.some.inj h)) (fun h => hb3 (Option.some.inj h))
              rw [hd1, hd2, he1, he2]; exact ⟨by simp only [haddr_dvr], rfl⟩
  constructor
  · intro pn pd hp hc hw hns
    obtain ⟨hdom1, hcom1⟩ := hpre pn pd hp hc hw hns; obtain ⟨hdom_iff, hev_eq⟩ := hrun_eq pn pd
    refine ⟨hdom_iff.mp hdom1, fun st' out hok2 => ?_⟩
    have hok1 := hev_eq.trans hok2
    exact (commitStores_fsReadEquiv heqE (cliRunEval_empty_st_invariants initPhys initSlots hrmPhys hrmSlots hrmStack fs₁.entries _ _ _ hok1) (hcom1 st' out hok1)).1
  · unfold cliExecEval
    cases hp : parseCliAddress uuidTryParse (cmdAddrBytes cmd) with
    | none => exact outcomeDirReadEquiv_exited 2 [] heqE (fun _ _ => ⟨rfl, rfl⟩)
    | some p =>
      rcases p with ⟨pn, pd⟩; dsimp only
      by_cases hcap : coins.length ≤ FILE_CAP ∧ cmdWithinStdinCap cmd origStdin = true
      · simp only [hcap]
        by_cases hsend : cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length
        · simp only [hsend]; exact outcomeDirReadEquiv_exited 1 [] heqE (fun _ _ => ⟨rfl, rfl⟩)
        · simp only [hsend]; obtain ⟨_, hev_eq⟩ := hrun_eq pn pd; rw [← hev_eq]
          cases hev : cliRunEval hops fs₁.entries (cmdToCallVal cmd pn pd) {} (cmdEffInput cmd origStdin) coins with
          | panic => trivial
          | err => exact outcomeDirReadEquiv_exited 1 [] heqE (fun _ _ => ⟨rfl, rfl⟩)
          | ok res =>
            rcases res with ⟨st', out⟩
            obtain ⟨_, heq_fin, hpub_fin⟩ := commitStores_fsReadEquiv heqE
              (cliRunEval_empty_st_invariants initPhys initSlots hrmPhys hrmSlots hrmStack fs₁.entries _ _ _ hev)
              ((hpre pn pd hp hcap.1 hcap.2 hsend).2 st' out hev)
            exact outcomeDirReadEquiv_exited 0 out heq_fin hpub_fin
      · simp only [hcap, ↓reduceIte]; exact outcomeDirReadEquiv_exited 2 [] heqE (fun _ _ => ⟨rfl, rfl⟩)

/-! ## 6. Address-Parametric `pqInputsFor` & Clause-by-Clause `cliExecEval` Bridges (`OA-1e`) -/

theorem pqInputsFor_files_loadable {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    (cmd : Cmd) {extra : List (String × List (BitVec 8))} (hex : ∀ f ∈ extra, LoadableFile f)
    {coins : List (BitVec 8)} (hc : coins.length < 2 ^ 31) (stdin : List (BitVec 8)) :
    ∀ f ∈ (pqInputsFor realPEParams aA aB st cmd extra coins stdin).files, LoadableFile f := by
  intro f hf; dsimp only [pqInputsFor] at hf; simp only [List.mem_append, List.mem_singleton] at hf
  rcases hf with (he | hx) | rfl
  · exact loadableFiles_encodeDirFor hpair hdom f he
  · exact hex f hx
  · exact loadableFile_coins hc

private theorem initFsState_entries (i : ProcessInputs) :
    (initFsState i).entries = (filesFold i.files (dirsFold i.dirs {})).entries := rfl

theorem pqInputsFor_coins_entry (W : PEParams) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    (st : PqParty) (cmd : Cmd) {extra : List (String × List (BitVec 8))} (hex : BundleFilesFlatRaw extra)
    (coins stdin : List (BitVec 8)) :
    (initFsState (cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin))).entries
      (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coins) := by
  have hflat := flatTwoTierFiles_pqInputsFor W hpair st cmd hex coins stdin
  have hnorm_c : normalizePath (cStringOfBytes coinsPathBytes) = ["coins"] := by
    rw [cStringOfBytes_static.2.2.2.1]; exact normalizePath_single validComp_rootFiles.2.2.2
  have hfq : MainBridge1.IsFileQueryPath ["coins"] := by
    refine ⟨by simp, fun d hd he => ?_, fun _ he => by simp at he⟩
    rw [List.singleton_inj] at he; subst he
    simp only [MainBridge1.pqTopDirNames, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with h | h | h | h | h | h | h <;> exact absurd h (by decide)
  rw [hnorm_c, initFsState_entries]
  have hfiles_eq : (cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin)).files =
      (pqInputsFor W aA aB st cmd extra coins stdin).files := rfl
  rw [hfiles_eq, (filesFold_entries_of_flat hflat _).2.1 ["coins"] hfq]
  have hrev : revLookup (pqInputsFor W aA aB st cmd extra coins stdin).files ["coins"] = some coins := by
    dsimp only [pqInputsFor]; rw [revLookup_append]
    have hc1 : revLookup [(coinsFile, coins)] ["coins"] = some coins := by
      unfold revLookup coinsFile; rw [normalizePath_single validComp_rootFiles.2.2.2]; simp; rfl
    rw [hc1]; rfl
  rw [hrev]

theorem cliExec_valid_of_run
    {rd : (FsPath → Option FsEntry) → CliCallVal → StoresState → List (BitVec 8) → List (BitVec 8) → Prop}
    {re : (FsPath → Option FsEntry) → CliCallVal → StoresState → List (BitVec 8) → List (BitVec 8) → HrmEval (StoresState × List (BitVec 8))}
    (cmd : Cmd) (addr : Address) (fs0 : FsState) (coins origStdin : List (BitVec 8))
    (hv : ValidCliAddress addr) (haddr : cmdAddrBytes cmd = bytesOfString addr.text)
    (hcoins : coins.length ≤ FILE_CAP) (hwin : cmdWithinStdinCap cmd origStdin = true)
    (hns : ¬ (cmdIsSend cmd = true ∧ maxPlaintextBytes < origStdin.length))
    (hdom : rd fs0.entries (cmdToCallVal cmd (bytesOfString addr.name) (BitVec.ofNat 8 addr.device)) {} (cmdEffInput cmd origStdin) coins)
    (hcom : ∀ st' out, re fs0.entries (cmdToCallVal cmd (bytesOfString addr.name) (BitVec.ofNat 8 addr.device)) {} (cmdEffInput cmd origStdin) coins = .ok (st', out) →
      CommitStoresValid fs0.entries st') :
    cliExecPre rd re cmd fs0.entries coins origStdin ∧
    cliExecEval re cmd fs0 coins origStdin =
      match re fs0.entries (cmdToCallVal cmd (bytesOfString addr.name) (BitVec.ofNat 8 addr.device)) {} (cmdEffInput cmd origStdin) coins with
      | .panic => .aborted | .err => .exited 1 [] (fsView fs0)
      | .ok (st', out) => .exited 0 out (fsView { fs0 with entries := commitStoresEntries fs0.entries st' }) := by
  have hadr := parseCliAddress_validCliAddress hv
  refine ⟨fun pn pd hp _ _ _ => ?_, ?_⟩
  · rw [haddr, hadr] at hp; injection hp with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩; exact ⟨hdom, hcom⟩
  · unfold cliExecEval; rw [haddr, hadr]; simp only [hcoins, hwin, and_self, ↓reduceIte, hns]

theorem cliExec_recvOverStdinCap_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {aA aB : Address} (hpair : ValidAddressPair aA aB) (st : PqParty)
    (c : List (BitVec 8)) (rc : BitVec 256) (hgt : c.length > stdinCapBytes) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputsFor realPEParams aA aB st c rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (addrOfParty aA aB st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) c ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) c = .exited 2 [] (filesOf inp.files) := by
  intro hops inp fs0 cmd
  have hwin_f : cmdWithinStdinCap cmd c = false := by dsimp only [cmdWithinStdinCap, cmd]; rw [stdin_cap_eq]; exact decide_eq_false (by omega)
  refine ⟨fun _ _ _ _ hw _ => (by rw [hwin_f] at hw; cases hw), ?_⟩
  unfold cliExecEval; dsimp only [fs0, cmdAddrBytes, cmd] at hwin_f ⊢
  rw [parseCliAddress_validCliAddress (validCliAddress_of_pair hpair st.party.other)]
  simp only [hwin_f, Bool.false_eq_true, and_false, ↓reduceIte, fsView_initFsState]; rfl

theorem cliExec_initNone_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {aA aB : Address} (hpair : ValidAddressPair aA aB) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {files : List (String × List (BitVec 8))} (hflat_f : BundleFilesFlatRaw files)
    (t : List.Vector (BitVec 8) initiateTapeLen)
    (hrd_none : readBundleData?
      (initFsState (cliProcessInputs (pqInitInputsFRawFor realPEParams aA aB st files t))).entries
      (bytesOfString bundleDir) (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device) = none) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let fRaw := pqInitInputsFRawFor realPEParams aA aB st files t
    let fs0 := initFsState (cliProcessInputs fRaw)
    let cmd := Cmd.init (addrOfParty aA aB st.party.other) bundleDir
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries t.toList [] ∧
    cliExecEval (cliRunEval hops) cmd fs0 t.toList [] = .exited 1 [] (filesOf fRaw.files) := by
  intro hops fRaw fs0 cmd
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st) (cmd := cmd) (coins := t.toList) (stdin := []) hpair (by simp [cmd]) hflat_f
  have hres_own := (storesEval_pqInputsFor hpair hdom (cmd := cmd) (coins := t.toList) (stdin := []) (by simp [cmd]) hflat_f).1
  have hb_all := bundleAllValidRead_pqInitFor (W := realPEParams) (aA := aA) (aB := aB) (st := st) (peer := addrOfParty aA aB st.party.other) (coins := t.toList) (stdin := []) hpair hflat_f
  have hev_err : cliRunEval hops fs0.entries (cmdToCallVal cmd (bytesOfString (addrOfParty aA aB st.party.other).name) (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device)) {} (cmdEffInput cmd []) t.toList = .err := by
    dsimp only [fs0, fRaw, pqInitInputsFRawFor, cmd, cmdToCallVal, cmdEffInput, cliRunEval, hops, concreteHrmModelOps] at hres_own hrd_none ⊢; rw [hres_own, hrd_none]
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom hops) (re := cliRunEval hops)
    cmd (addrOfParty aA aB st.party.other) fs0 t.toList []
    (validCliAddress_of_pair hpair st.party.other) rfl (by rw [t.toList_length, file_cap_val]; decide) rfl (by simp [cmd, cmdIsSend])
    (by dsimp only [fs0, fRaw, pqInitInputsFRawFor, cmd, cmdToCallVal, cmdEffInput, cliRunDom, hops, concreteHrmModelOps] at hdvr hres_own hb_all hrd_none ⊢; rw [hres_own, hrd_none]; exact ⟨hdvr.1 [] nofun, hb_all, nofun⟩)
    (by rw [hev_err]; exact nofun)
  exact ⟨hpre, by rw [hev, hev_err, fsView_initFsState]; rfl⟩

theorem cliExec_pqRecvOther_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {aA aB : Address} (hpair : ValidAddressPair aA aB) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    (c : List (BitVec 8)) (rc : BitVec 256) (hcap : c.length ≤ stdinCapBytes)
    (hn2 : c.head? ≠ some wireWhisper) (hn3 : c.head? ≠ some wirePrekey) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputsFor realPEParams aA aB st c rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (addrOfParty aA aB st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) c ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) c = .exited 1 [] (filesOf inp.files) := by
  intro hops inp fs0 cmd
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st) (cmd := cmd) (coins := keyToBytes32 rc) (stdin := c) hpair nil_dirs_bundle bundleFlat_nil
  have hres_own := (storesEval_pqInputsFor hpair hdom (cmd := cmd) (coins := keyToBytes32 rc) (stdin := c) nil_dirs_bundle bundleFlat_nil).1
  obtain ⟨hdom_o, hev_o⟩ := cliRun_recv_other_eq hops fs0.entries _ _ _ _ c (keyToBytes32 rc) hres_own hn2 hn3
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom hops) (re := cliRunEval hops)
    cmd (addrOfParty aA aB st.party.other) fs0 (keyToBytes32 rc) c
    (validCliAddress_of_pair hpair st.party.other) rfl (by simp [file_cap_val])
    (by dsimp only [cmdWithinStdinCap, cmd]; rw [stdin_cap_eq]; exact decide_eq_true hcap) (by simp [cmd, cmdIsSend])
    (by dsimp only [cmdToCallVal, cmdEffInput]; rw [hdom_o]; exact ⟨hdvr.1 [] nofun, trivial⟩)
    (by dsimp only [cmdToCallVal, cmdEffInput]; rw [hev_o]; exact nofun)
  exact ⟨hpre, by rw [hev]; dsimp only [cmdToCallVal, cmdEffInput]; rw [hev_o, fsView_initFsState]; rfl⟩

theorem cliExec_prekey_of_hrm_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {aA aB : Address} (hpair : ValidAddressPair aA aB) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    {body : List (BitVec 8)} {pm : PreKeySignalMessage} (rc : BitVec 256)
    (hcap : (wirePrekey :: body).length ≤ stdinCapBytes) (hparse : pksmParse body = some pm)
    (hdom_pk : handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K pops sops
      (initFsState (cliProcessInputs (pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc))).entries
      pm (bytesOfString (addrOfParty aA aB st.party.other).name) (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device)
      (bytesOfString (addrOfParty aA aB st.party).name) (BitVec.ofNat 8 (addrOfParty aA aB st.party).device) [] [] [] [] [] [] [] (keyToBytes32 rc)) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (addrOfParty aA aB st.party.other)
    let evalRes := handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops fs0.entries pm
      (bytesOfString (addrOfParty aA aB st.party.other).name) (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device)
      (bytesOfString (addrOfParty aA aB st.party).name) (BitVec.ofNat 8 (addrOfParty aA aB st.party).device) [] [] [] [] [] [] [] (keyToBytes32 rc)
    (∀ st' out, (match evalRes with
       | .panic => HrmEval.panic | .err => .err
       | .ok (pt, c1, c2, c3, c4, c5, c6) =>
         .ok (({ identityOwn := c1, identityPeers := c2, kyberOneTime := c3, kyberLastResort := c4, oneTime := c5, sessions := c6 } : StoresState), pt)) = .ok (st', out) →
      CommitStoresValid fs0.entries st') →
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) (wirePrekey :: body) ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) =
      match evalRes with
      | .panic => .aborted | .err => .exited 1 [] (filesOf inp.files)
      | .ok (pt, c1, c2, c3, c4, c5, c6) =>
        .exited 0 pt (fsView { fs0 with entries := (commitStoresEntries fs0.entries
          { identityOwn := c1, identityPeers := c2, kyberOneTime := c3, kyberLastResort := c4, oneTime := c5, sessions := c6 }) }) := by
  intro hops inp fs0 cmd evalRes hcom_ok
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st) (cmd := cmd) (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) hpair nil_dirs_bundle bundleFlat_nil
  have hres_own := (storesEval_pqInputsFor hpair hdom (cmd := cmd) (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil).1
  obtain ⟨hdom3, hev3⟩ := cliRun_recv_3 hops fs0.entries _ _ _ _ body (keyToBytes32 rc) hres_own
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom hops) (re := cliRunEval hops)
    cmd (addrOfParty aA aB st.party.other) fs0 (keyToBytes32 rc) (wirePrekey :: body)
    (validCliAddress_of_pair hpair st.party.other) rfl (by simp [file_cap_val])
    (by dsimp only [cmdWithinStdinCap, cmd]; rw [stdin_cap_eq]; exact decide_eq_true hcap) (by simp [cmd, cmdIsSend])
    (by dsimp only [cmdToCallVal, cmdEffInput, wirePrekey]; rw [hdom3, hparse]; exact ⟨hdvr.1 [] nofun, fun pm' hpm' => Option.some.inj hpm' ▸ hdom_pk⟩)
    (by dsimp only [cmdToCallVal, cmdEffInput, wirePrekey]; rw [hev3, hparse]; exact hcom_ok)
  refine ⟨hpre, ?_⟩; rw [hev]; dsimp only [cmdToCallVal, cmdEffInput, wirePrekey]; rw [hev3, hparse]; dsimp only [hops, concreteHrmModelOps, evalRes]
  rcases handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K pops sops fs0.entries pm
      (bytesOfString (addrOfParty aA aB st.party.other).name) (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device)
      (bytesOfString (addrOfParty aA aB st.party).name) (BitVec.ofNat 8 (addrOfParty aA aB st.party).device)
      [] [] [] [] [] [] [] (keyToBytes32 rc) with _ | _ | ⟨_, _, _, _, _, _, _⟩ <;>
    [rfl; (rw [fsView_initFsState]; rfl); rfl]

theorem cliExec_pksmParseNone_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (initPhys initSlots : Nat) (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {aA aB : Address} (hpair : ValidAddressPair aA aB) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    (body : List (BitVec 8)) (rc : BitVec 256) (hcap : (wirePrekey :: body).length ≤ stdinCapBytes)
    (hnone : pksmParse body = none) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputsFor realPEParams aA aB st (wirePrekey :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (addrOfParty aA aB st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) (wirePrekey :: body) ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wirePrekey :: body) = .exited 1 [] (filesOf inp.files) := by
  intro hops inp fs0 cmd
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st) (cmd := cmd) (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) hpair nil_dirs_bundle bundleFlat_nil
  have hres_own := (storesEval_pqInputsFor hpair hdom (cmd := cmd) (coins := keyToBytes32 rc) (stdin := wirePrekey :: body) nil_dirs_bundle bundleFlat_nil).1
  obtain ⟨hdom3, hev3⟩ := cliRun_recv_3 hops fs0.entries _ _ _ _ body (keyToBytes32 rc) hres_own
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom hops) (re := cliRunEval hops)
    cmd (addrOfParty aA aB st.party.other) fs0 (keyToBytes32 rc) (wirePrekey :: body)
    (validCliAddress_of_pair hpair st.party.other) rfl (by simp [file_cap_val])
    (by dsimp only [cmdWithinStdinCap, cmd]; rw [stdin_cap_eq]; exact decide_eq_true hcap) (by simp [cmd, cmdIsSend])
    (by dsimp only [cmdToCallVal, cmdEffInput, wirePrekey]; rw [hdom3, hnone]; exact ⟨hdvr.1 [] nofun, nofun⟩)
    (by dsimp only [cmdToCallVal, cmdEffInput, wirePrekey]; rw [hev3, hnone]; exact nofun)
  exact ⟨hpre, by rw [hev]; dsimp only [cmdToCallVal, cmdEffInput, wirePrekey]; rw [hev3, hnone, fsView_initFsState]; rfl⟩

theorem cliExec_initFiles_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    (X : UnreachedPqxdhPrimitives) {aA aB : Address} (hpair : ValidAddressPair aA aB)
    {st : PqParty} (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    (hs_none : st.session = none) {files : List (String × List (BitVec 8))}
    (hflat_f : BundleFilesFlatRaw files) (hcap : BundleReadWithinCap (filesOf files) bundleDir)
    {b : PreKeyBundleFields} (hparse : parseBundleDir (filesOf files) bundleDir = some (publicBundleOf b))
    (t : List.Vector (BitVec 8) initiateTapeLen) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let fRaw := pqInitInputsFRawFor realPEParams aA aB st files t
    let fs0 := initFsState (cliProcessInputs fRaw)
    let cmd := Cmd.init (addrOfParty aA aB st.party.other) bundleDir
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries t.toList [] ∧
    cliExecEval (cliRunEval hops) cmd fs0 t.toList [] =
      pqxdhExpectedOutcomeFor realPEParams aA aB fRaw (pqInitModelFor X realPEParams st b t) := by
  intro hops fRaw fs0 cmd
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st) (cmd := cmd) (coins := t.toList) (stdin := []) hpair (by simp [cmd]) hflat_f
  have hres_own := (storesEval_pqInputsFor hpair hdom (cmd := cmd) (coins := t.toList) (stdin := []) (by simp [cmd]) hflat_f).1
  have hb_all := bundleAllValidRead_pqInitFor (W := realPEParams) (aA := aA) (aB := aB) (st := st) (peer := addrOfParty aA aB st.party.other) (coins := t.toList) (stdin := []) hpair hflat_f
  have hrd := readBundleData?_eq_some_of_parse_publicBundleFor (W := realPEParams) (aA := aA) (aB := aB) (st := st)
    (peer := addrOfParty aA aB st.party.other) (coins := t.toList) (stdin := []) hpair hflat_f hcap hparse (BitVec.ofNat 8 (addrOfParty aA aB st.party.other).device)
  have hinit_br := handshakeInitiate_bridge_for hlaws X hpair hdom hs_none hflat_f b t
  have hdom_init := handshakeInitDom_of_readBundleData?_for hlaws hpair hdom hs_none hflat_f t hrd
  dsimp only [fs0, fRaw, pqInitInputsFRawFor, cmd] at hdvr hres_own hb_all hrd hinit_br hdom_init ⊢
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom hops) (re := cliRunEval hops)
    (.init (addrOfParty aA aB st.party.other) bundleDir) (addrOfParty aA aB st.party.other)
    (initFsState (cliProcessInputs (pqInputsFor realPEParams aA aB st (.init (addrOfParty aA aB st.party.other) bundleDir) files t.toList []))) t.toList []
    (validCliAddress_of_pair hpair st.party.other) rfl (by rw [t.toList_length, file_cap_val]; decide) rfl (by simp [cmdIsSend])
    (by dsimp only [cmdToCallVal, cmdEffInput, cliRunDom, hops, concreteHrmModelOps]; rw [hres_own, hrd]; exact ⟨hdvr.1 [] nofun, hb_all, fun _ hbd => Option.some.inj hbd ▸ hdom_init⟩)
    (by
      intro st' out hok; dsimp only [cmdToCallVal, cmdEffInput, cliRunEval, hops, concreteHrmModelOps] at hok; rw [hres_own, hrd] at hok; dsimp only at hok
      rcases hpq : pqInitModelFor X realPEParams st b t with _ | (_ | ⟨st_m, out_m⟩) <;> rw [hpq] at hinit_br
      · rw [hinit_br] at hok; cases hok
      · rw [hinit_br] at hok; cases hok
      · obtain ⟨_, x, g, hev_i, _, hrec_le⟩ := hinit_br; rw [hev_i] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
        exact (commit_peer_session_fsView_for (W := realPEParams) (aA := aA) (aB := aB) (st := st)
          (cmd := .init (addrOfParty aA aB st.party.other) bundleDir) (coins := t.toList) (stdin := []) hpair (by simp) hflat_f ⟨⟨b.idPub⟩⟩ x g hrec_le).1)
  refine ⟨hpre, ?_⟩; rw [hev]; dsimp only [cmdToCallVal, cmdEffInput, cliRunEval, hops, concreteHrmModelOps]; rw [hres_own, hrd]; dsimp only
  unfold pqxdhExpectedOutcomeFor observe
  rcases hpq : pqInitModelFor X realPEParams st b t with _ | (_ | ⟨st_m, out_m⟩) <;> rw [hpq] at hinit_br
  · rw [hinit_br]; rfl
  · rw [hinit_br]; dsimp only [Option.map]; rw [fsView_initFsState]; rfl
  · obtain ⟨rfl, x, g, hev_i, rfl, hrec_le⟩ := hinit_br; rw [hev_i]; dsimp only [Option.map]
    rw [(commit_peer_session_fsView_for (W := realPEParams) (aA := aA) (aB := aB) (st := st)
      (cmd := .init (addrOfParty aA aB st.party.other) bundleDir) (coins := t.toList) (stdin := []) hpair (by simp) hflat_f ⟨⟨b.idPub⟩⟩ x g hrec_le).2]

theorem cliExec_pqSend_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {aA aB : Address} (hpair : ValidAddressPair aA aB) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64) (_hm_lt : m.length < 2 ^ 32) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqSendInputsFor realPEParams aA aB st m r
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.send (addrOfParty aA aB st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries r.toList m ∧
    cliExecEval (cliRunEval hops) cmd fs0 r.toList m =
      if m.length > stdinCapBytes then .exited 2 [] (filesOf inp.files)
      else if m.length > maxPlaintextBytes then .exited 1 [] (filesOf inp.files)
      else pqxdhExpectedOutcomeFor realPEParams aA aB inp (pqSendModelFor realPEParams aA aB st m r.toList) := by
  intro hops inp fs0 cmd
  have hadr := parseCliAddress_validCliAddress (validCliAddress_of_pair hpair st.party.other)
  have hr_cap : r.toList.length ≤ FILE_CAP := by rw [r.toList_length, file_cap_val]; decide
  by_cases hgt_in : m.length > stdinCapBytes
  · have hwin_f : cmdWithinStdinCap cmd m = false := by dsimp only [cmdWithinStdinCap, cmd]; rw [stdin_cap_eq]; exact decide_eq_false (by omega)
    refine ⟨fun _ _ _ _ hw _ => (by rw [hwin_f] at hw; cases hw), ?_⟩
    unfold cliExecEval; dsimp only [fs0, cmdAddrBytes, cmd] at hwin_f ⊢; rw [hadr]
    simp only [hwin_f, Bool.false_eq_true, and_false, ↓reduceIte, hgt_in, fsView_initFsState]; rfl
  · have hle_in_cap : m.length ≤ stdinCapBytes := Nat.le_of_not_lt hgt_in
    have hwin_t : cmdWithinStdinCap cmd m = true := by simp [cmdWithinStdinCap, cmd, stdin_cap_eq, hle_in_cap]
    by_cases hgt_pt : m.length > maxPlaintextBytes
    · refine ⟨fun _ _ _ _ _ hn => absurd ⟨rfl, hgt_pt⟩ hn, ?_⟩
      unfold cliExecEval; dsimp only [fs0, cmdAddrBytes, cmd]; rw [hadr]
      have hw' : cmdWithinStdinCap (.send (addrOfParty aA aB st.party.other)) m = true := hwin_t
      simp only [hr_cap, hw', and_self, ↓reduceIte, cmdIsSend, hgt_in, show maxPlaintextBytes < m.length from hgt_pt, fsView_initFsState]; rfl
    · have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st) (cmd := cmd) (coins := r.toList) (stdin := m) hpair nil_dirs_bundle bundleFlat_nil
      have hres_own := (storesEval_pqInputsFor hpair hdom (cmd := cmd) (coins := r.toList) (stdin := m) nil_dirs_bundle bundleFlat_nil).1
      obtain ⟨hdom_enc, hcm_len, henc_br⟩ := ratchetEnc_bridge_for hlaws hpair hdom m r hle_in_cap
      dsimp only [fs0, inp, pqSendInputsFor, cmd] at hdvr hres_own hdom_enc hcm_len henc_br ⊢
      obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom hops) (re := cliRunEval hops)
        (.send (addrOfParty aA aB st.party.other)) (addrOfParty aA aB st.party.other)
        (initFsState (cliProcessInputs (pqInputsFor realPEParams aA aB st (.send (addrOfParty aA aB st.party.other)) [] r.toList m))) r.toList m
        (validCliAddress_of_pair hpair st.party.other) rfl hr_cap hwin_t (by simp [cmdIsSend, hgt_pt])
        (by
          dsimp only [cmdToCallVal, cmdEffInput, cliRunDom, hops, concreteHrmModelOps]; rw [hres_own]; dsimp only
          refine ⟨hdvr.1 [] nofun, ⟨hdom_enc, fun prev sd otr hls hotr => ?_⟩, hcm_len⟩
          have hload := evalLoadSession_pqInputsFor hlaws hpair hdom (cmd := .send (addrOfParty aA aB st.party.other)) (coins := r.toList) (stdin := m) nil_dirs_bundle bundleFlat_nil
          rw [hload] at hls; cases hs : st.session with | none => simp [hs] at hls | some xg =>
            rcases xg with ⟨x, g⟩; simp only [hs, Option.map, Option.some.injEq, Prod.mk.injEq] at hls; rcases hls with ⟨_, rfl⟩
            obtain ⟨⟨g₀, hR, _, hsess⟩, _, _⟩ := hdom.1 x g hs
            rw [hlaws.otrExtract_ofSession x g (hsess ▸ reachPqFor_senderChainClamped hR)] at hotr
            have hpqr : otr.pqrState = g₀.session.pqRatchetState := (otrFromSessionState_pqrState hotr).trans (congrArg SessionState.pqRatchetState hsess.symm)
            refine ⟨hlaws.otrPqrValid_topStateTight _ (hpqr ▸ reachPqFor_topStateTight hR), fun _ => ?_, Or.inl hlaws.allow_excuse⟩
            have h64 : 64 ≤ r.toList.length := by simp [List.Vector.toList_length]
            by_cases hpan : sendPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) otr.pqrState (coinsTapePad r.toList) = true
            · exact Or.inl hpan
            · right; rw [Bool.not_eq_true] at hpan
              have hpan0 : (pqxdhSpqrSession realPEParams).sendPanics g₀.session.pqRatchetState r.toList = false := by
                rw [sendPanicsB_eq_sendPanicsPureB] at hpan; change sendPanicsPureB _ _ _ _ = false
                unfold sendPanicsPureB at hpan ⊢; rwa [← send_fst_coinsTapePad_64 _ _ _ _ h64, ← hpqr]
              have hsm := reachPqFor_spqr_send_some_or_panic hR h64 hpan0
              change ((toSpqrModel _ _).send _ _).isSome = true at hsm ⊢; unfold toSpqrModel at hsm ⊢; dsimp only at hsm ⊢; rwa [send_fst_coinsTapePad_64 _ _ _ _ h64, hpqr])
        (by
          intro st' out hok; dsimp only [cmdToCallVal, cmdEffInput, cliRunEval, hops, concreteHrmModelOps] at hok; rw [hres_own] at hok; dsimp only at hok
          rcases hpq : pqSendModelFor realPEParams aA aB st m r.toList with _ | (_ | ⟨st_m, wire⟩) <;> rw [hpq] at henc_br
          · rw [henc_br] at hok; cases hok
          · rw [henc_br] at hok; cases hok
          · obtain ⟨_, remIk, x, g', hev_e, _, _, hrec_le⟩ := henc_br; rw [hev_e] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
            exact (commit_peer_session_fsView_for (W := realPEParams) (aA := aA) (aB := aB) (st := st)
              (cmd := .send (addrOfParty aA aB st.party.other)) (coins := r.toList) (stdin := m) hpair nil_dirs_bundle bundleFlat_nil remIk x g' hrec_le).1)
      refine ⟨hpre, ?_⟩; rw [hev]; simp only [hgt_in, hgt_pt, ↓reduceIte]
      dsimp only [cmdToCallVal, cmdEffInput, cliRunEval, hops, concreteHrmModelOps]; rw [hres_own]; dsimp only
      unfold pqxdhExpectedOutcomeFor observe
      rcases hpq : pqSendModelFor realPEParams aA aB st m r.toList with _ | (_ | ⟨st_m, wire⟩) <;> rw [hpq] at henc_br
      · rw [henc_br]; rfl
      · rw [henc_br]; dsimp only [Option.map]; rw [fsView_initFsState]; rfl
      · obtain ⟨cm, remIk, x, g', hev_e, hwire, rfl, hrec_le⟩ := henc_br; rw [hev_e]; dsimp only [Option.map]; rw [hwire]
        rw [(commit_peer_session_fsView_for (W := realPEParams) (aA := aA) (aB := aB) (st := st)
          (cmd := .send (addrOfParty aA aB st.party.other)) (coins := r.toList) (stdin := m) hpair nil_dirs_bundle bundleFlat_nil remIk x g' hrec_le).2]

theorem cliExec_pqRecvWhisper_for {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (hlaws : CliProtocolFullLawsFor pops sops) (initPhys initSlots : Nat)
    (hrmPhys hrmSlots : Nat → Nat) (hrmStack : Nat)
    {aA aB : Address} (hpair : ValidAddressPair aA aB) {st : PqParty}
    (hdom : PqxdhPartyInSpecDomainFor realPEParams aA aB st)
    (body : List (BitVec 8)) (rc : BitVec 256) (hcap : (wireWhisper :: body).length ≤ stdinCapBytes) :
    let hops := concreteHrmModelOps pops sops initPhys initSlots hrmPhys hrmSlots hrmStack
    let inp := pqRecvInputsFor realPEParams aA aB st (wireWhisper :: body) rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (addrOfParty aA aB st.party.other)
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries (keyToBytes32 rc) (wireWhisper :: body) ∧
    cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 rc) (wireWhisper :: body) =
      pqxdhExpectedOutcomeFor realPEParams aA aB inp (pqRecvWhisperModelFor realPEParams aA aB st body rc) := by
  intro hops inp fs0 cmd
  have hbody_le : body.length ≤ stdinCapBytes := by simp only [List.length_cons] at hcap; omega
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams) (aA := aA) (aB := aB) (st := st) (cmd := cmd) (coins := keyToBytes32 rc) (stdin := wireWhisper :: body) hpair nil_dirs_bundle bundleFlat_nil
  have hres_own := (storesEval_pqInputsFor hpair hdom (cmd := cmd) (coins := keyToBytes32 rc) (stdin := wireWhisper :: body) nil_dirs_bundle bundleFlat_nil).1
  obtain ⟨hdom2, hev2⟩ := cliRun_recv_2 hops fs0.entries _ _ _ _ body (keyToBytes32 rc) hres_own
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom hops) (re := cliRunEval hops)
    cmd (addrOfParty aA aB st.party.other) fs0 (keyToBytes32 rc) (wireWhisper :: body)
    (validCliAddress_of_pair hpair st.party.other) rfl (by simp [file_cap_val])
    (by dsimp only [cmdWithinStdinCap, cmd]; rw [stdin_cap_eq]; exact decide_eq_true hcap) (by simp [cmd, cmdIsSend])
    (by dsimp only [cmdToCallVal, cmdEffInput, wireWhisper]; rw [hdom2]; exact ⟨hdvr.1 [] nofun, fun sm htf => (ratchetDecSignal_bridge_for hlaws hpair hdom rc hbody_le htf).1⟩)
    (by
      intro st' out hok; dsimp only [cmdToCallVal, cmdEffInput, wireWhisper] at hok; rw [hev2] at hok; dsimp only [hops, concreteHrmModelOps, fs0, inp, pqRecvInputsFor, wireWhisper] at hok
      rcases htf : SignalMessage.tryFrom protoSignalCodec body with _ | sm <;> rw [htf] at hok
      · cases hok
      · dsimp only at hok; have hbr := (ratchetDecSignal_bridge_for hlaws hpair hdom rc hbody_le htf).2
        dsimp only [pqRecvInputsFor, wireWhisper] at hbr
        rcases hpq : pqRecvWhisperModelFor realPEParams aA aB st body rc with _ | (_ | ⟨st_m, pt⟩) <;> rw [hpq] at hbr
        · rw [hbr] at hok; cases hok
        · rw [hbr] at hok; cases hok
        · obtain ⟨remIk, x, g', hev_d, _, hrec_le⟩ := hbr; rw [hev_d] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
          exact (commit_peer_session_fsView_for (W := realPEParams) (aA := aA) (aB := aB) (st := st)
            (cmd := .recv (addrOfParty aA aB st.party.other)) (coins := keyToBytes32 rc) (stdin := 2#8 :: body) hpair nil_dirs_bundle bundleFlat_nil remIk x g' hrec_le).1)
  refine ⟨hpre, ?_⟩; rw [hev]; dsimp only [cmdToCallVal, cmdEffInput, wireWhisper]; rw [hev2]; dsimp only [hops, concreteHrmModelOps, fs0, inp, pqRecvInputsFor, wireWhisper]
  rcases htf : SignalMessage.tryFrom protoSignalCodec body with _ | sm
  · have hmod_err : pqRecvWhisperModelFor realPEParams aA aB st body rc = some none := by unfold pqRecvWhisperModelFor; cases st.session <;> simp [htf]
    rw [hmod_err]; unfold pqxdhExpectedOutcomeFor observe; dsimp only [Option.map]; rw [fsView_initFsState]; rfl
  · dsimp only; have hbr := (ratchetDecSignal_bridge_for hlaws hpair hdom rc hbody_le htf).2
    dsimp only [pqRecvInputsFor, wireWhisper] at hbr; unfold pqxdhExpectedOutcomeFor observe
    rcases hpq : pqRecvWhisperModelFor realPEParams aA aB st body rc with _ | (_ | ⟨st_m, pt⟩) <;> rw [hpq] at hbr
    · rw [hbr]; rfl
    · rw [hbr]; dsimp only [Option.map]; rw [fsView_initFsState]; rfl
    · obtain ⟨remIk, x, g', hev_d, rfl, hrec_le⟩ := hbr; rw [hev_d]; dsimp only [Option.map]
      rw [(commit_peer_session_fsView_for (W := realPEParams) (aA := aA) (aB := aB) (st := st)
        (cmd := .recv (addrOfParty aA aB st.party.other)) (coins := keyToBytes32 rc) (stdin := 2#8 :: body) hpair nil_dirs_bundle bundleFlat_nil remIk x g' hrec_le).2]

end LibsignalBinary.Proofs.Cli.MainBridge8
