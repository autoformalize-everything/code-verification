/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier1b.RoundtripRefute
public import BugInjection.Proofs.Computational.Tier1b.RealCryptoCerts
public import BugInjection.Proofs.Computational.Tier1b.Bug09Witness
public import BugInjection.Proofs.Computational.Tier1b.WitnessCommon
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecDefs -- proof-setup: allow-public-import
public import Computational.Specifications.LibsignalCli.RealUnreachedPrims
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge
import LibsignalBinary.Proofs.SpqrV1.InitFacts
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.SessionRecord1
import LibsignalBinary.Proofs.Cli.MainBridge1
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5

/-!
# Image-Free Computational Witness for `Synthetic/Bug16` (`synthetic-exit1-eager-session-commit`)

Constructs a concrete session-free responder `PqParty` (`bug16StB0`) and a canonical PQXDH
`PreKeyMessageFields` (`bug16Msg`) whose **outer** version is `4` (`currentVersion`) while its
**inner** `SignalMessage` has version `3` (`preKyberVersion`), with **zero** `rfl_kernel` calls:
1. `bug16_stB0_in_domain`: `PqxdhPartyInSpecDomain realPEParams bug16StB0`.
2. `bug16_pksmParse`: `pksmParse bug16Msg.bytes = some pm` succeeds because
   `PreKeySignalMessage::try_from` accepts `3 ≤ inner.messageVersion ≤ 4` independently of outer
   version `4`.
3. `bug16_model_reject`: clean `pqRecvPrekeyModel X realPEParams bug16StB0 bug16Msg bug16Rc =
   some none` (`exit 1`, files unchanged, so `"sessions/<alice>"` remains `none`) because
   `SessionState.tryDecryptFromRecord` immediately rejects `record.version (4) ≠ inner.version (3)`.
4. `bug16_hproc_eq`, `bug16_bobSd_serBounded`, `bug16_commit_sess_valid`: `process_prekey_impl`
   succeeds cleanly via certified X25519 keys (`RealCryptoCerts`) and terminating Kyber-1024
   (`Bug09Witness.bug09KpkSec_terminates`), producing `bug16BobSd` (`sessionVersion = 4`) before
   `Synthetic/Bug16`'s early `store_session` + eager `Dir::put` writes `"sessions/<alice>"` to disk
   and `try_decrypt_from_record` immediately exits on the `4 ≠ 3` version mismatch without ever
   invoking `try_decrypt_with_state` or `spqr::recv`.
5. `bug16_refute_of_exit1_dirty_session`: any `cliRun elf bug16Inputs` exiting `1` with
   `"sessions/<alice>"` written to disk unconditionally proves `BinaryRefinementRefuted`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.Tier1b.Bug16Witness

open Arm64
open Arm64.Process (ElfImage bytesOfString initFsState)
open AtomSep (cStringOfBytes updateFsEntries)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates kyber1024Decaps)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519PubFromSecretRef x25519Ref)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair MessageType PrivateKey ProtoSignalMessage PublicKey
  SessionState SignalMessage currentVersion initializeRecipientSession macLength
  preKyberVersion
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (
  WireType encodeBytesField encodeKey encodeUint32Field encodeVarint protoSignalCodec
  protoSignalCodec_roundTrip
)
open CryptoVerification.E2E (
  LocalIdentity PEParams PreKeyMessageFields RecordExtras ResponderPreKeySecrets
  UnreachedPqxdhPrimitives djbKey encodeVarint_length_le keyPairOf kyberKey ofU8
  pqxdhSpqrSession realUnreachedPrims responderRecordExtras toU8 wirePrekey
)
open CryptoVerification.SignalSession (
  Address Cmd Inputs Outcome PqKyberKey PqParty PqSignedKey PqxdhPartyInSpecDomain
  cliProcessInputs cliRun encodeDir fileCapBytes filesOf fsView kyberRecordBytes
  observe partyAddress pqRecvInputs pqRecvPrekeyModel pqxdhExpectedOutcome
  preKeysNamedBy realCrypto realPEParams realPqxdhPrims sessionFile signedRecordBytes
  stdinCapBytes
)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (publicKeyIsCanonicalPure)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (protoSessionNew)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeRecordStructure)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhAcceptEval pqxdhBobEval pqxdhDeriveKeys
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool kemKeyPairOpt)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (curveKeyPairDecode)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  DirValidRead dirEffectivePath dirGetOpt evalGetIdentityKeyPair evalGetKyberPreKey
  evalGetLocalRegId evalGetSignedPreKey evalLoadSession evalPeerIdentity
  sessionsDirBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (handshakeProcessPrekeyEval)
open LibsignalBinary.Proofs.Cli.RatchetDefs (SessionStructureCloneBounded)
open LibsignalBinary.Proofs.Cli.MainExecDefs (CommitEntryValid)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor addrOfParty pqRecvInputsFor pqRecvInputsFor_partyAddress
  pqxdhPartyInSpecDomainFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliProtocolOps cliSpqrInitB2A cliSpqrInitB2A_false_eq cliStoresSpqrOps
)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open LibsignalBinary.Proofs.Cli.MainBridge1 (
  FlatTwoTierFiles filesOf_eq_of_flat isFileQueryPathB isFileQueryPathB_iff revLookup
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  flatTwoTierFiles_pqInputsFor normalizePath_encodeDirFor_paths validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  SessionDataBounded dirValidRead_pqInputsFor sessionDataBounded_of_parts
  sessionDataParts_bobInit spkFileBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  bytesToKey_keyToBytes32 deserialize_djbKey evalLoadSession_pqInputsFor
  keyToBytes32_bytesToKey32 pksmParse_bounds pksmParse_canonical_bytes
  storesEval_pqInputsFor
)
open BugInjection.Computational (BinaryRefinementRefuted)
open BugInjection.Proofs.Computational.Tier1b.RoundtripRefute (
  binaryRefinementRefuted_of_recvPrekey_ne
)
open BugInjection.Proofs.Computational.Tier1b.RealCryptoCerts (
  certDh14 certDh14Bytes certDh36 certDh36Bytes certDh46 certDh46Bytes
  certPk1 certPk3 certPk4 certPk6 certSk3 certSk4
  certDh36_eq_ref certDh41_eq_ref certDh46_eq_ref certPk3_eq_ref certPk4_eq_ref
  certSk3_clamped certSk4_clamped
)
open BugInjection.Proofs.Computational.Tier1b.Bug09Witness (
  bug09KpkPub bug09KpkSec bug09KpkSec_terminates
)
open BugInjection.Proofs.Computational.Tier1b.WitnessCommon (
  encodeBytesField_length_le encodeUint32Field_length_le handshakeProcessPrekeyEval_responder1
  pqParty_responder1_in_domain preKeyMessageFields_bytes_length_le
)

/-! ## 1. Concrete Responder Party & Version-Mismatched Pre-Key Message -/

/-- `CliProtocolModelOps` for `Bug16`: stock `cliProtocolOps` with `allowSampleNttExcuse := False`. -/
@[expose] noncomputable def bug16ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with allowSampleNttExcuse := False }

/-- Responder identity key pair (`certSk3`, `certPk3`). -/
@[expose] def bug16IdB : KeyPair := ⟨⟨certPk3⟩, ⟨certSk3⟩⟩

/-- Responder signed pre-key pair (`certSk4`, `certPk4`). -/
@[expose] def bug16SpkB : KeyPair := ⟨⟨certPk4⟩, ⟨certSk4⟩⟩

/-- Responder local identity (`idPriv = certSk3`, `regId = 2`). -/
@[expose] def bug16MeB : LocalIdentity := { idPriv := certSk3, regId := 2#32 }

/-- Concrete session-free responder `PqParty` (`Party.B`) with SPK #1 and last-resort Kyber #1. -/
@[expose] def bug16StB0 : PqParty :=
  { party := .B
    me := bug16MeB
    peerId := none
    session := none
    signed := [(1#32, { priv := certSk4, sig := List.Vector.replicate 64 0#8, timestamp := 0#64 })]
    oneTime := []
    kyberOneTime := []
    kyberLastResort :=
      [(1#32, { pub := bug09KpkPub, sec := bug09KpkSec,
                sig := List.Vector.replicate 64 0#8, timestamp := 0#64 }, [])] }

/-- Inner protobuf payload (`ratchetKey = djbKey certPk6`, `counter = 0`, `ciphertext = [0]`). -/
@[expose] def bug16InnerProto : ProtoSignalMessage :=
  { ratchetKey := some (djbKey certPk6)
    counter := some 0#32
    previousCounter := some 0#32
    ciphertext := some [0#8]
    pqRatchet := none
    addresses := none }

/-- Wire bytes of the version-3 (`0x33`) inner `SignalMessage`. -/
@[expose] def bug16InnerBytes : List (BitVec 8) :=
  0x33#8 :: (protoSignalCodec.encode bug16InnerProto ++ List.replicate 8 0#8)

/-- Parsed inner `SignalMessage` (`messageVersion = 3#8`). -/
@[expose] def bug16InnerSm : SignalMessage :=
  { messageVersion := preKyberVersion
    senderRatchetKey := ⟨certPk6⟩
    counter := 0#32
    previousCounter := 0#32
    ciphertext := [0#8]
    pqRatchet := []
    addresses := none
    serialized := bug16InnerBytes }

/-- Forged PQXDH `PreKeyMessageFields` (outer version `4`, inner `SignalMessage` version `3`). -/
@[expose] def bug16Msg : PreKeyMessageFields :=
  { regId := 1#32
    opkId := none
    spkId := 1#32
    kpkId := 1#32
    kyberCt := bug09KpkPub
    baseKey := certPk6
    idPub := certPk1
    inner := bug16InnerBytes }

/-- Receive coins (`0^32`). -/
@[expose] def bug16Rc : BitVec 256 := 0#256

/-- Peer address (`partyAddress .A`) and own address (`partyAddress .B`). -/
@[expose] def bug16PeerAddr : Address := partyAddress .A
@[expose] def bug16MyAddr : Address := partyAddress .B
@[expose] def bug16RName : List (BitVec 8) := bytesOfString bug16PeerAddr.name
@[expose] def bug16RDev : BitVec 8 := BitVec.ofNat 8 bug16PeerAddr.device
@[expose] def bug16LName : List (BitVec 8) := bytesOfString bug16MyAddr.name
@[expose] def bug16LDev : BitVec 8 := BitVec.ofNat 8 bug16MyAddr.device

/-- Concrete CLI inputs for `Bug16`'s single `recv` call. -/
@[expose] noncomputable def bug16Inputs : Inputs :=
  pqRecvInputs realPEParams bug16StB0 (wirePrekey :: bug16Msg.bytes) bug16Rc

/-- Initial engine filesystem entries for `bug16Inputs`. -/
@[expose] noncomputable def bug16Entries : Arm64.FsPath → Option Arm64.FsEntry :=
  (initFsState (cliProcessInputs bug16Inputs)).entries

/-- Session file relative path bytes (`"sessions/00000000-0000-4000-8000-000000000001.1"`). -/
@[expose] def bug16SessRelBytes : List (BitVec 8) :=
  dirEffectivePath sessionsDirBytes (addressTextBytes bug16RName bug16RDev)

/-! ## 2. Domain Validity, Wire Parsing, & Clean Model Rejection -/

theorem keyPairOf_certSk3 :
    keyPairOf realPEParams.C certSk3 = bug16IdB := by
  unfold keyPairOf bug16IdB
  change KeyPair.mk ⟨x25519PubFromSecretRef (clampScalar certSk3)⟩ ⟨clampScalar certSk3⟩ = _
  rw [certSk3_clamped, certPk3_eq_ref]

theorem keyPairOf_certSk4 :
    keyPairOf realPEParams.C certSk4 = bug16SpkB := by
  unfold keyPairOf bug16SpkB
  change KeyPair.mk ⟨x25519PubFromSecretRef (clampScalar certSk4)⟩ ⟨clampScalar certSk4⟩ = _
  rw [certSk4_clamped, certPk4_eq_ref]

private theorem encodeDir_bug16_fast :
    encodeDir realPEParams bug16StB0 =
      [(CryptoVerification.SignalSession.addressFile,
          CryptoVerification.SignalSession.textBytes (partyAddress .B).text),
       (CryptoVerification.SignalSession.identityKeyPairFile,
          CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
            ⟨djbKey certPk3, certSk3.toList⟩),
       (CryptoVerification.SignalSession.registrationIdFile,
          CryptoVerification.SignalSession.le32 2#32),
       (CryptoVerification.SignalSession.signedPreKeyFile 1#32,
          CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure.encode
            ⟨1#32, djbKey certPk4, certSk4.toList, (List.Vector.replicate 64 0#8).toList, 0#64⟩),
       (CryptoVerification.SignalSession.lastResortKyberPreKeyFile 1#32,
          kyberRecordBytes 1#32
            { pub := bug09KpkPub, sec := bug09KpkSec,
              sig := List.Vector.replicate 64 0#8, timestamp := 0#64 }),
       (CryptoVerification.SignalSession.baseKeysFile 1#32, [])] := by
  unfold encodeDir signedRecordBytes bug16StB0 bug16MeB
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.cons_append, List.nil_append, List.append_nil]
  rw [keyPairOf_certSk3, keyPairOf_certSk4]
  rfl

/-- `bug16StB0` lies in `PqxdhPartyInSpecDomain realPEParams` (`0-sorry`, zero `rfl_kernel`). -/
theorem bug16_stB0_in_domain : PqxdhPartyInSpecDomain realPEParams bug16StB0 :=
  pqParty_responder1_in_domain .B bug16MeB 1#32
    { priv := certSk4, sig := List.Vector.replicate 64 0#8, timestamp := 0#64 }
    1#32 { pub := bug09KpkPub, sec := bug09KpkSec, sig := List.Vector.replicate 64 0#8, timestamp := 0#64 }

private theorem bug16_inner_len_le : bug16InnerBytes.length ≤ 200 := by
  unfold bug16InnerBytes protoSignalCodec CryptoVerification.LibsignalProtoCodec.encode bug16InnerProto
  simp only [List.length_cons, List.length_append, List.length_replicate]
  have := encodeBytesField_length_le 1 (djbKey certPk6)
  have := encodeUint32Field_length_le 2 0#32
  have := encodeUint32Field_length_le 3 0#32
  have := encodeBytesField_length_le 4 [0#8]
  have : (encodeBytesField 5 none).length = 0 := rfl
  have : (encodeBytesField 6 none).length = 0 := rfl
  have : (djbKey certPk6).length = 33 := by simp [djbKey]
  have : ([0#8] : List (BitVec 8)).length = 1 := rfl
  omega

/-- `bug16InnerBytes` parses via `SignalMessage.tryFrom` to `bug16InnerSm` (`messageVersion = 3`). -/
theorem bug16_tryFrom_inner :
    SignalMessage.tryFrom protoSignalCodec bug16InnerBytes = .ok bug16InnerSm := by
  set protoBs := protoSignalCodec.encode bug16InnerProto
  have hrt : protoSignalCodec.decode protoBs = some bug16InnerProto := by
    apply protoSignalCodec_roundTrip
    intro v hv
    dsimp only [bug16InnerProto] at hv
    rcases hv with hv | hv | hv | hv
    · simp only [Option.some.injEq] at hv; subst hv
      have h33 : (djbKey certPk6).length = 33 := by simp [djbKey]
      omega
    · simp only [Option.some.injEq] at hv; subst hv; decide
    · cases hv
    · cases hv
  have hml : (List.replicate 8 (0#8 : BitVec 8)).length = macLength := rfl
  have hlen : bug16InnerBytes.length - macLength = protoBs.length + 1 := by
    change (0x33#8 :: (protoBs ++ List.replicate 8 0#8)).length - macLength = protoBs.length + 1
    rw [List.length_cons, List.length_append, hml]; omega
  have hProtoEq : (bug16InnerBytes.take (bug16InnerBytes.length - macLength)).drop 1 = protoBs := by
    rw [hlen]
    change ((0x33#8 :: (protoBs ++ List.replicate 8 0#8)).take (protoBs.length + 1)).drop 1 = protoBs
    rw [List.take_succ_cons, List.drop_succ_cons, List.drop_zero, List.take_left]
  have hDec : protoSignalCodec.decode
      ((bug16InnerBytes.take (bug16InnerBytes.length - macLength)).drop 1) = some bug16InnerProto := by
    rw [hProtoEq]; exact hrt
  have hLenGe : ¬ (bug16InnerBytes.length < macLength + 1) := by
    change ¬ ((0x33#8 :: (protoBs ++ List.replicate 8 0#8)).length < macLength + 1)
    rw [List.length_cons, List.length_append, hml]; omega
  have hPkDeser : PublicKey.deserialize (djbKey certPk6) = .ok ⟨certPk6⟩ :=
    deserialize_djbKey certPk6
  have hhead : (bug16InnerBytes.headD 0 >>> 4 : BitVec 8) = preKyberVersion := rfl
  have hlt1 : ¬ (preKyberVersion < preKyberVersion) := by decide
  have hlt2 : ¬ (currentVersion < preKyberVersion) := by decide
  unfold SignalMessage.tryFrom
  simp only [hLenGe, ↓reduceIte, hhead, hlt1, hlt2, hDec]
  dsimp only [bug16InnerProto]
  rw [hPkDeser]
  rfl

/-- Length bounds for `wirePrekey :: bug16Msg.bytes` and `bug16Msg.inner`. -/
theorem bug16_stdin_le : (wirePrekey :: bug16Msg.bytes).length ≤ stdinCapBytes := by
  have hin : bug16Msg.inner.length ≤ 200 := bug16_inner_len_le
  have hbytes_le := preKeyMessageFields_bytes_length_le bug16Msg (by omega)
  have hcap : stdinCapBytes = 1048576 := rfl
  simp only [List.length_cons]; omega

theorem bug16_inner_lt : bug16Msg.inner.length + 2048 < 2 ^ 32 := by
  have h := bug16_inner_len_le
  change bug16InnerBytes.length + 2048 < 2 ^ 32
  omega

/-- Canonical `PreKeySignalMessage::try_from` result for `bug16Msg.bytes`. -/
theorem bug16_pksmParse :
    ∃ pm : PreKeySignalMessage,
      pksmParse bug16Msg.bytes = some pm ∧
      pm.message = bug16InnerSm ∧
      pm.messageVersion = 4#8 ∧
      pm.registrationId = 1#32 ∧
      pm.preKeyId = none ∧
      pm.signedPreKeyId = 1#32 ∧
      pm.kyberPayload = some ⟨1#32, kyberKey bug09KpkPub⟩ ∧
      pm.baseKey = ⟨certPk6⟩ ∧
      pm.identityKey = ⟨⟨certPk1⟩⟩ ∧
      pm.serialized = bug16Msg.bytes := by
  obtain ⟨pm, hparse, _, hmsg, _, hver, hreg, hopk, hspk, hkpk, hbk, hik⟩ :=
    (pksmParse_canonical_bytes bug16Msg (by have := bug16_inner_lt; omega)).2
      bug16InnerSm bug16_tryFrom_inner
  exact ⟨pm, hparse, hmsg, hver, hreg, hopk, hspk, hkpk, hbk, hik,
    (pksmParse_bounds hparse).1⟩

/-- Clean `pqRecvPrekeyModel` unconditionally rejects `bug16Msg` (`some none`) for every `X`,
because `initializeRecipientSession` sets `version = 4` while `bug16InnerSm.messageVersion = 3`. -/
theorem bug16_model_reject (X : UnreachedPqxdhPrimitives) :
    pqRecvPrekeyModel X realPEParams bug16StB0 bug16Msg bug16Rc = some none := by
  have hrecv :
      CryptoVerification.E2E.recvPrekeyState X realPEParams .B bug16MeB
        { spkId := 1#32, spkPriv := certSk4, kpkId := 1#32,
          kpkPub := bug09KpkPub, kpkSec := bug09KpkSec, opk := none }
        bug16Msg bug16Rc = some none := by
    unfold CryptoVerification.E2E.recvPrekeyState
    rw [show bug16Msg.inner = bug16InnerBytes from rfl, bug16_tryFrom_inner]
    dsimp only
    rw [ite_eq_right (by decide)]
    cases SignalPqxdh.Model.acceptKeys _ _ with
    | none => rfl
    | some dk =>
      dsimp only
      unfold SessionState.tryDecryptFromRecord
      have hne : (initializeRecipientSession (pqxdhSpqrSession realPEParams)
          ⟨(keyPairOf realPEParams.C bug16MeB.idPriv).publicKey⟩ ⟨⟨bug16Msg.idPub⟩⟩
          (keyPairOf realPEParams.C certSk4)
          (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey))
          (bytesToKey32 (ofU8 dk.pqrKey))).version.toNat ≠
          bug16InnerSm.messageVersion.toNat := by
        change (4#32 : BitVec 32).toNat ≠ (3#8 : BitVec 8).toNat
        decide
      rw [ite_eq_left_of_eq_true _ _ (eq_true hne)]
  unfold pqRecvPrekeyModel
  dsimp only [bug16Msg, bug16StB0]
  rw [bug16_tryFrom_inner]
  dsimp only [PqParty.trusts, preKeysNamedBy, List.lookup]
  simp only [beq_self_eq_true, Option.map_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [show CryptoVerification.E2E.recvPrekeyState X realPEParams .B bug16MeB
      { spkId := 1#32, spkPriv := certSk4, kpkId := 1#32,
        kpkPub := bug09KpkPub, kpkSec := bug09KpkSec, opk := none }
      { regId := 1#32, opkId := none, spkId := 1#32, kpkId := 1#32,
        kyberCt := bug09KpkPub, baseKey := certPk6, idPub := certPk1, inner := bug16InnerBytes }
      bug16Rc = some none from hrecv]

/-! ## 3. Bob PQXDH Session Construction, Serialization Bounds, & `CommitEntryValid` -/

/-- Raw 160-byte PQXDH secrets concatenated by Bob on `bug16Msg`. -/
@[expose] noncomputable def bug16Secrets : List (BitVec 8) :=
  List.replicate 32 0xff#8 ++ certDh14Bytes ++ certDh36Bytes ++ certDh46Bytes ++
    kyber1024Decaps bug09KpkSec.toList bug09KpkPub.toList

/-- Derived `(rootKey, chainKey, pqrKey)` produced by `pqxdhDeriveKeys realCrypto.F bug16Secrets`. -/
@[expose] noncomputable def bug16Derived : List (BitVec 8) × ChainKey × List (BitVec 8) :=
  pqxdhDeriveKeys realCrypto.F bug16Secrets

/-- `SignalPqxdh.DRKey` view of `bug16Derived`. -/
@[expose] noncomputable def bug16Dk : SignalPqxdh.DRKey :=
  { rootKey := toU8 bug16Derived.1
    chainKey := toU8 (keyToBytes32 bug16Derived.2.1.key)
    pqrKey := toU8 bug16Derived.2.2 }

/-- Bob's newly initialized `SessionState` inside `process_prekey_impl`. -/
@[expose] noncomputable def bug16St0 : SessionState (List (BitVec 8)) :=
  initializeRecipientSession (pqxdhSpqrSession realPEParams) ⟨⟨certPk3⟩⟩ ⟨⟨certPk1⟩⟩ bug16SpkB
    (bytesToKey32 bug16Derived.1) bug16Derived.2.1.key (bytesToKey32 bug16Derived.2.2)

/-- Bob's serialized `ProtoSessionData` returned by `process_prekey_impl` (`sessionVersion = 4`). -/
@[expose] noncomputable def bug16BobSd : ProtoSessionData :=
  ProtoSessionData.ofSession (pqSessionOf (responderRecordExtras bug16MeB bug16Msg) ⟨.B, bug16St0, 1, [1]⟩)

/-- Exact session record bytes written eagerly to `"sessions/<alice>"` by `Bug16`. -/
@[expose] noncomputable def bug16SessBs : List (BitVec 8) :=
  encodeRecordStructure [] (some bug16BobSd)

/-- Dirty filesystem map after `Bug16`'s eager `Dir::put` writes `bug16SessBs`. -/
@[expose] noncomputable def bug16DirtyEntries : Arm64.FsPath → Option Arm64.FsEntry :=
  updateFsEntries bug16Entries (normalizePath (cStringOfBytes bug16SessRelBytes))
    (some (.file bug16SessBs))

private theorem pqxdhSpqrSession_init_b2a_eq (k : BitVec 256) :
    (pqxdhSpqrSession realPEParams).init .b2a k =
      CryptoVerification.LibsignalSpqrV1.spqrV1Init realCrypto.F realPqxdhPrims.K .b2a k := rfl

private theorem bug16_derived_lengths :
    bug16Derived.1.length = 32 ∧ bug16Derived.2.1.index = 0#32 ∧ bug16Derived.2.2.length = 32 := by
  unfold bug16Derived pqxdhDeriveKeys
  have h96 : (CryptoGames.HKDF.hkdf realCrypto.F none bug16Secrets
      LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes 96).length = 96 := by
    unfold CryptoGames.HKDF.hkdf CryptoGames.HKDF.hkdfExpand
    rw [show (96 + 31) / 32 = 3 by decide, List.length_take,
      LibsignalBinary.Proofs.Protocol.CryptoHkdf1.hkdfBlocks_flatten_length]
    decide
  refine ⟨?_, rfl, ?_⟩
  · rw [List.length_take, h96]; decide
  · rw [List.length_take, List.length_drop, h96]; decide

theorem bug16_bobEval_ok :
    ∃ bobSd0 : ProtoSessionData,
      bug16ProtocolOps.bobEval ⟨⟨certPk3⟩⟩ ⟨certSk3⟩ bug16SpkB ⟨⟨certPk1⟩⟩ ⟨certPk6⟩
        bug09KpkPub.toList bug09KpkSec.toList (kyberKey bug09KpkPub) none false bug16SpkB =
        .ok bobSd0 ∧
      { bobSd0 with remoteRegistrationId := 1#32, localRegistrationId := 2#32 } = bug16BobSd := by
  obtain ⟨hrk32, hck_idx, _⟩ := bug16_derived_lengths
  have hcan : publicKeyIsCanonicalPure ⟨certPk6⟩ = true := by decide
  have hdh1 : ((x25519Ref certSk4 certPk1).toList == List.replicate 32 0#8) = false := by
    rw [certDh41_eq_ref]; decide
  have hdh2 : ((x25519Ref certSk3 certPk6).toList == List.replicate 32 0#8) = false := by
    rw [certDh36_eq_ref]; decide
  have hdh3 : ((x25519Ref certSk4 certPk6).toList == List.replicate 32 0#8) = false := by
    rw [certDh46_eq_ref]; decide
  have hacc : pqxdhAcceptEval realCrypto.F kyber1024Decaps ⟨certSk3⟩ bug16SpkB ⟨⟨certPk1⟩⟩
      ⟨certPk6⟩ bug09KpkSec.toList (kyberKey bug09KpkPub) none = Except.ok bug16Derived := by
    unfold pqxdhAcceptEval kyberKey bug16SpkB
    simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdh1, hdh2, hdh3,
      show ((8#8 : BitVec 8) != 8#8) = false by decide,
      show ((8#8 :: bug09KpkPub.toList).length != 1569) = false by simp]
    unfold bug16Derived bug16Secrets
    rw [certDh41_eq_ref, certDh36_eq_ref, certDh46_eq_ref]
    rfl
  have h1 : bug16ProtocolOps.bobEval ⟨⟨certPk3⟩⟩ ⟨certSk3⟩ bug16SpkB ⟨⟨certPk1⟩⟩ ⟨certPk6⟩
      bug09KpkPub.toList bug09KpkSec.toList (kyberKey bug09KpkPub) none false bug16SpkB =
      Except.ok { protoSessionNew 4#8 ⟨⟨certPk3⟩⟩ ⟨⟨certPk1⟩⟩
              bug16Derived.1 ⟨certPk6⟩ (cliSpqrInitB2A false bug16Derived.2.2) with
            senderChain := some
              { senderRatchetKey := bug16SpkB.publicKey.serialize
                senderRatchetKeyPrivate := bug16SpkB.privateKey.bytes.toList
                messageKeys := []
                chainKey := some (.ofChainKey bug16Derived.2.1) } } := by
    change pqxdhBobEval realCrypto.F kyber1024Decaps cliSpqrInitB2A ⟨⟨certPk3⟩⟩ ⟨certSk3⟩ bug16SpkB
      ⟨⟨certPk1⟩⟩ ⟨certPk6⟩ bug09KpkPub.toList bug09KpkSec.toList (kyberKey bug09KpkPub) none false
      bug16SpkB = _
    unfold pqxdhBobEval
    rw [hacc]
  refine ⟨_, h1, ?_⟩
  rw [cliSpqrInitB2A_false_eq bug16Derived.2.2]
  dsimp only [bug16BobSd, ProtoSessionData.ofSession, pqSessionOf, bug16St0,
    responderRecordExtras, bug16Msg, bug16MeB]
  unfold protoSessionNew initializeRecipientSession SessionState.new SessionState.setSenderChain
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData.ofSenderChain
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainKeyData.ofChainKey
    currentVersion
  simp only [Option.map_some, Option.getD_some, List.map_nil]
  rw [pqxdhSpqrSession_init_b2a_eq,
    show keyToBytes32 (bytesToKey32 bug16Derived.1) = bug16Derived.1 from
      keyToBytes32_bytesToKey32 hrk32,
    show bug16Derived.2.1 = ⟨bug16Derived.2.1.key, 0#32⟩ by
      cases hck : bug16Derived.2.1; rw [hck] at hck_idx; exact congrArg _ hck_idx,
    show (⟨certPk6⟩ : PublicKey).serialize = djbKey certPk6 from rfl]
  rfl

/-- `process_prekey_impl` succeeds on `bug16Entries` and `pm`, returning `bug16BobSd`. -/
theorem bug16_hproc_eq {pm : PreKeySignalMessage}
    (hpm_ver : pm.messageVersion = 4#8) (hpm_reg : pm.registrationId = 1#32)
    (hpm_opk : pm.preKeyId = none) (hpm_spk : pm.signedPreKeyId = 1#32)
    (hpm_kpk : pm.kyberPayload = some ⟨1#32, kyberKey bug09KpkPub⟩)
    (hpm_bk : pm.baseKey = ⟨certPk6⟩) (hpm_ik : pm.identityKey = ⟨⟨certPk1⟩⟩) :
    handshakeProcessPrekeyEval bug16ProtocolOps bug16Entries pm bug16RName bug16LName
      [] [] [] [] [] [] none = some ([], bug16BobSd, some (1#32, 1#32), none) := by
  obtain ⟨bobSd0, hbob_ok, hbob_sd⟩ := bug16_bobEval_ok
  exact handshakeProcessPrekeyEval_responder1 bug16ProtocolOps bug16StB0 bug16_stB0_in_domain
    bug16MeB certSk4 bug09KpkPub bug09KpkSec bug16IdB bug16SpkB (kyberKey bug09KpkPub)
    bug16Rc (wirePrekey :: bug16Msg.bytes) pm bobSd0 bug16BobSd
    rfl keyPairOf_certSk3 keyPairOf_certSk4 rfl rfl hpm_ver hpm_spk hpm_kpk hpm_opk
    (by rw [hpm_ik, hpm_bk]; exact hbob_ok) (by rw [hpm_reg]; exact hbob_sd)

/-- `bug16BobSd` has `sessionVersion = 4`, triggering `4 ≠ 3` before `try_decrypt_with_state`. -/
theorem bug16_bobSd_ver : bug16BobSd.sessionVersion = 4#32 := rfl

theorem bug16_bobSd_shape :
    ∃ sc : LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData,
      bug16BobSd.senderChain = some sc ∧
      sc.messageKeys = [] ∧
      bug16BobSd.receiverChains = [] ∧
      bug16BobSd.pendingPreKey = none ∧
      bug16BobSd.pendingKyberPreKey = none ∧
      bug16BobSd.localIdentityPublic.length ≠ 0 ∧
      bug16BobSd.remoteIdentityPublic.length ≠ 0 ∧
      bug16BobSd.rootKey.length ≠ 0 ∧
      bug16BobSd.aliceBaseKey.length ≠ 0 ∧
      bug16BobSd.pqRatchetState.length ≠ 0 := by
  obtain ⟨st, _, hst_eq, hst_ne⟩ := CryptoVerification.LibsignalSpqrV1.spqrV1Init_eq
    realCrypto.F realPqxdhPrims.K .b2a (bytesToKey32 bug16Derived.2.2)
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, by decide, by decide, ?_, by decide, ?_⟩
  · change (keyToBytes32 (bytesToKey32 bug16Derived.1)).length ≠ 0
    rw [keyToBytes32_bytesToKey32 bug16_derived_lengths.1, bug16_derived_lengths.1]
    decide
  · change (CryptoVerification.LibsignalSpqrV1.spqrV1Init realCrypto.F realPqxdhPrims.K .b2a
      (bytesToKey32 bug16Derived.2.2)).length ≠ 0
    rw [hst_eq]
    exact List.length_pos_of_ne_nil hst_ne |>.ne'

theorem bug16_ver_mismatch :
    (if (bug16BobSd.sessionVersion == 0#32) = true then 2#32 else bug16BobSd.sessionVersion) ≠
      bug16InnerSm.messageVersion.zeroExtend 32 := by
  rw [bug16_bobSd_ver]
  decide

/-- `bug16BobSd` satisfies `SessionDataBounded`, `SessionStructureCloneBounded`, and `sessSerBounded`. -/
theorem bug16_bobSd_bounded : SessionDataBounded bug16BobSd := by
  have h1 : ofU8 bug16Dk.rootKey = bug16Derived.1 :=
    LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.ofU8_toU8 _
  have h2 : bytesToKey32 (ofU8 bug16Dk.chainKey) = bug16Derived.2.1.key := by
    rw [show ofU8 bug16Dk.chainKey = keyToBytes32 bug16Derived.2.1.key from
      LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.ofU8_toU8 _]
    exact bytesToKey_keyToBytes32 bug16Derived.2.1.key
  have h3 : ofU8 bug16Dk.pqrKey = bug16Derived.2.2 :=
    LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.ofU8_toU8 _
  have hparts := (sessionDataParts_bobInit realPEParams .B bug16MeB bug16Msg ⟨⟨certPk3⟩⟩ bug16SpkB
    (bytesToKey32 (ofU8 bug16Dk.rootKey)) (bytesToKey32 (ofU8 bug16Dk.chainKey))
    (bytesToKey32 (ofU8 bug16Dk.pqrKey))).1
  rw [h1, h2, h3] at hparts
  exact sessionDataBounded_of_parts hparts

theorem bug16_bobSd_cloneBounded : SessionStructureCloneBounded bug16BobSd :=
  bug16_bobSd_bounded.1

theorem bug16_bobSd_serBounded : cliStoresSpqrOps.sessSerBounded [] (some bug16BobSd) := by
  have hlaws := cliProtocolFullLawsFor_holds
  exact hlaws.sessSerBounded_of_bounded [] bug16BobSd (Nat.zero_le _) nofun bug16_bobSd_bounded

/-- `CommitEntryValid` for `Bug16`'s eager write of `"sessions/<alice>"` on `bug16Entries`. -/
theorem bug16_commit_sess_valid :
    CommitEntryValid bug16Entries sessionsDirBytes
      (addressTextBytes bug16RName bug16RDev) bug16SessBs := by
  have hpair := validAddressPair_partyAddress
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug16StB0)
    (cmd := .recv bug16PeerAddr) (extra := []) (coins := keyToBytes32 bug16Rc)
    (stdin := wirePrekey :: bug16Msg.bytes) hpair (by intro _ h; cases h) (by intro _ h; cases h)
  have hsess_vr := hdvr.2.2.2.2.1 bug16PeerAddr (validCliAddress_of_pair hpair .A) [] nofun
  unfold LibsignalBinary.Proofs.Cli.StoresDefs.DirValidRead at hsess_vr
  dsimp only [LibsignalBinary.Proofs.Cli.StoresDefs.dirLookup] at hsess_vr
  have hser_le : bug16SessBs.length ≤ Arm64.FS_SAFE_MAX_FILESIZE := by
    have h2cap : bug16SessBs.length ≤ 2 * LibsignalBinary.Proofs.Protocol.SessionRecord1.FILE_CAP :=
      bug16_bobSd_serBounded.2.2.2.1
    unfold LibsignalBinary.Proofs.Protocol.SessionRecord1.FILE_CAP at h2cap
    unfold Arm64.FS_SAFE_MAX_FILESIZE
    omega
  have hpeer : LibsignalBinary.Proofs.Cli.AddressParamDefs.ValidCliAddress (partyAddress .A) :=
    validCliAddress_of_pair hpair .A
  have hat_len : 1 ≤ (addressTextBytes bug16RName bug16RDev).length ∧
      (addressTextBytes bug16RName bug16RDev).length ≤ 4096 := by
    dsimp only [bug16RName, bug16RDev, bug16PeerAddr]
    rw [LibsignalBinary.Proofs.Cli.MainBridge2.addressTextBytes_validCliAddress hpeer]
    have hbd := LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length hpeer
    simp only [bytesOfString, List.length_map, String.length_toList]; omega
  exact ⟨hat_len.1, hat_len.2, hsess_vr.1, hsess_vr.2.1, hsess_vr.2.2.1, hser_le,
    hsess_vr.2.2.2.1, hsess_vr.2.2.2.2.1, hsess_vr.2.2.2.2.2⟩

/-! ## 4. Unconditional Filesystem Separation & Top-Level Refutation Helper -/

private theorem bug16_sessRel_norm :
    normalizePath (cStringOfBytes bug16SessRelBytes) =
      normalizePath (sessionFile (partyAddress .A)) ∧
    normalizePath (sessionFile (partyAddress .A)) = ["sessions", (partyAddress .A).text] := by
  have hpeer : LibsignalBinary.Proofs.Cli.AddressParamDefs.ValidCliAddress (partyAddress .A) :=
    validCliAddress_of_pair validAddressPair_partyAddress .A
  have hp0 := normalizePath_encodeDirFor_paths hpeer 0#32
  have hn_se : normalizePath (cStringOfBytes bug16SessRelBytes) = ["sessions", (partyAddress .A).text] := by
    have hs := LibsignalBinary.Proofs.Cli.MainBridge1.cStringOfBytes_static
    have vd_se := LibsignalBinary.Proofs.Cli.MainBridge1.validComp_storeDirs.2.1
    show normalizePath (cStringOfBytes (LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes
      LibsignalBinary.Proofs.Cli.StoresDefs.sessionsDirBytes
      (addressTextBytes bug16RName bug16RDev))) = _
    dsimp only [bug16RName, bug16RDev, bug16PeerAddr]
    rw [LibsignalBinary.Proofs.Cli.MainBridge2.addressTextBytes_validCliAddress hpeer,
        LibsignalBinary.Proofs.Cli.MainBridge1.cStringOfBytes_pathBytes, hs.2.2.2.2.2.1,
        LibsignalBinary.Proofs.Cli.AddressParamDefs.cStringOfBytes_validCliAddress hpeer]
    exact LibsignalBinary.Proofs.Cli.MainBridge1.normalizePath_pair vd_se
      (LibsignalBinary.Proofs.Cli.MainBridge2.validComp_validCliAddressText_mb hpeer)
  exact ⟨hn_se.trans hp0.2.2.2.2.2.1.symm, hp0.2.2.2.2.2.1⟩

private theorem bug16_expected_sess_none :
    filesOf bug16Inputs.files (sessionFile (partyAddress .A)) = none := by
  have hpair := validAddressPair_partyAddress
  have hpeer : LibsignalBinary.Proofs.Cli.AddressParamDefs.ValidCliAddress (partyAddress .A) :=
    validCliAddress_of_pair hpair .A
  have hflat : FlatTwoTierFiles bug16Inputs.files :=
    flatTwoTierFiles_pqInputsFor (W := realPEParams) (aA := partyAddress .A) (aB := partyAddress .B)
      (st := bug16StB0) (cmd := .recv bug16PeerAddr) (extra := []) (coins := keyToBytes32 bug16Rc)
      (stdin := wirePrekey :: bug16Msg.bytes) hpair (by intro _ h; cases h)
  have hlookup := filesOf_eq_of_flat hflat (sessionFile (partyAddress .A))
  rw [hlookup, bug16_sessRel_norm.2]
  have hns : ["sessions", (partyAddress .A).text] ∉
      CryptoVerification.SignalSession.stdioPaths.map normalizePath := fun hm =>
    (by decide : ∀ q ∈ CryptoVerification.SignalSession.stdioPaths.map normalizePath,
      q.head? ≠ some "sessions") _ hm rfl
  have hfq : isFileQueryPathB ["sessions", (partyAddress .A).text] = true :=
    (isFileQueryPathB_iff _).mpr ⟨by simp, fun _ _ he => by simp at he, fun _ he => by
      injection he with h1 _; revert h1; decide⟩
  simp only [hns, ↓reduceIte, hfq]
  unfold bug16Inputs pqRecvInputs CryptoVerification.SignalSession.pqInputs
  rw [encodeDir_bug16_fast]
  simp only [List.cons_append, List.nil_append, List.append_nil, revLookup]
  have hp1 := normalizePath_encodeDirFor_paths hpeer 1#32
  have hn_ne (p : String) (h : (normalizePath p).head? ≠ some "sessions") :
      normalizePath p ≠ ["sessions", (partyAddress .A).text] := fun heq => by
    rw [heq] at h; exact h rfl
  have h1 : normalizePath CryptoVerification.SignalSession.coinsFile ≠
      ["sessions", (partyAddress .A).text] := hn_ne _ (by decide)
  have h2 : normalizePath (CryptoVerification.SignalSession.baseKeysFile 1#32) ≠
      ["sessions", (partyAddress .A).text] := hn_ne _ (by rw [hp1.2.2.2.2.2.2.2.2.2.2]; decide)
  have h3 : normalizePath (CryptoVerification.SignalSession.lastResortKyberPreKeyFile 1#32) ≠
      ["sessions", (partyAddress .A).text] := hn_ne _ (by rw [hp1.2.2.2.2.2.2.2.2.2.1]; decide)
  have h4 : normalizePath (CryptoVerification.SignalSession.signedPreKeyFile 1#32) ≠
      ["sessions", (partyAddress .A).text] := hn_ne _ (by rw [hp1.2.2.2.2.2.2.1]; decide)
  have h5 : normalizePath CryptoVerification.SignalSession.registrationIdFile ≠
      ["sessions", (partyAddress .A).text] := hn_ne _ (by decide)
  have h6 : normalizePath CryptoVerification.SignalSession.identityKeyPairFile ≠
      ["sessions", (partyAddress .A).text] := hn_ne _ (by decide)
  have h7 : normalizePath CryptoVerification.SignalSession.addressFile ≠
      ["sessions", (partyAddress .A).text] := hn_ne _ (by decide)
  simp [h1, h2, h3, h4, h5, h6, h7]

/-- Any `exit 1` outcome whose filesystem contains a file at `"sessions/<alice>"` differs from the
clean `pqRecvPrekeyModel` expected outcome (where `"sessions/<alice>"` is absent). -/
theorem bug16_dirty_exit1_ne_expected (X : UnreachedPqxdhPrimitives)
    (entries' : Arm64.FsPath → Option Arm64.FsEntry) (sessBs : List (BitVec 8))
    (hSess : entries' (normalizePath (cStringOfBytes bug16SessRelBytes)) = some (.file sessBs)) :
    Outcome.exited 1 [] (fsView { entries := entries' }) ≠
    pqxdhExpectedOutcome realPEParams bug16Inputs
      (pqRecvPrekeyModel X realPEParams bug16StB0 bug16Msg bug16Rc) := by
  rw [bug16_model_reject X]
  unfold pqxdhExpectedOutcome observe
  intro hEq
  injection hEq with _ _ hFs
  have hAt := congrFun hFs (sessionFile (partyAddress .A))
  rw [bug16_expected_sess_none] at hAt
  have hns : normalizePath (sessionFile (partyAddress .A)) ∉
      CryptoVerification.SignalSession.stdioPaths.map normalizePath := by
    rw [bug16_sessRel_norm.2]
    exact fun hm => (by decide : ∀ q ∈ CryptoVerification.SignalSession.stdioPaths.map normalizePath,
      q.head? ≠ some "sessions") _ hm rfl
  unfold fsView FsState.files FsState.getEntry at hAt
  rw [ite_eq_right hns, ← bug16_sessRel_norm.1] at hAt
  have hne : (normalizePath (cStringOfBytes bug16SessRelBytes)).isEmpty = false := by
    rw [bug16_sessRel_norm.1, bug16_sessRel_norm.2]; rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hSess] at hAt
  cases hAt

/-- Top-level refutation combinator for `Synthetic/Bug16`: given a proof that `cliRun elf` on
`bug16Inputs` exits `1` with `stdout = []` and `"sessions/<alice>"` written to disk, concludes
`BinaryRefinementRefuted bytes` directly. -/
theorem bug16_refute_of_exit1_dirty_session {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (entries' : Arm64.FsPath → Option Arm64.FsEntry) (sessBs : List (BitVec 8))
    (hSess : entries' (normalizePath (cStringOfBytes bug16SessRelBytes)) = some (.file sessBs))
    (hRun : cliRun elf bug16Inputs = some (Outcome.exited 1 [] (fsView { entries := entries' }))) :
    BinaryRefinementRefuted bytes :=
  let bug16X : UnreachedPqxdhPrimitives := realUnreachedPrims (fun _ => ([], []))
  binaryRefinementRefuted_of_recvPrekey_ne hParse bug16X bug16StB0
    bug16_stB0_in_domain rfl bug16Msg bug16_stdin_le bug16_inner_lt bug16Rc hRun
    (bug16_dirty_exit1_ne_expected bug16X entries' sessBs hSess)

end BugInjection.Proofs.Computational.Tier1b.Bug16Witness
