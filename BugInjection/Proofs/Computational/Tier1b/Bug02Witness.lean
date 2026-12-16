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
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExec -- proof-setup: allow-public-import
public import Computational.Specifications.LibsignalCli.RealUnreachedPrims
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.SpqrV1.InitFacts
import LibsignalBinary.Proofs.Cli.MainBridge1
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5

/-!
# Image-Free Computational Witness for `Synthetic/Bug02` (`synthetic-unack-prekey-omitted`)

Constructs a concrete session-free initiator `PqParty` (`bug02StA0`), a valid signed responder
bundle (`bug02Bundle`, with `opk := none`, `kpkPub := bug09KpkPub`), and a 192-byte initiator
tape (`bug02Tape`) with **zero** `rfl_kernel` calls:
1. `bug02KpkPub_terminates`: `Kyber1024EncapsTerminates bug09KpkPub.toList`, derived directly from
   `Bug09Witness.bug09KpkSec_terminates` (same all-zero 32-byte matrix seed `ρ = 0^32`).
2. `bug02_stA0_in_domain`: `PqxdhPartyInSpecDomain realPEParams bug02StA0`.
3. `bug02Hops`: single happy-path `initDom`/`initEval` matching the mutated
   `libsignal_cli_handshake::initiate` (which omits `set_unacknowledged_pre_key_message` and
   `set_unacknowledged_kyber_pre_key_id`), with vacuous (`False`) `decPrekeyDom`/`encDom`/`decSignalDom`.
4. `bug02_init_exec_and_ne`: `cliExecPre` holds for `bug02Hops`, and the mutated `init` writes a
   strictly shorter `sessions/<peer>` protobuf record than the clean `pqInitModel` outcome
   (missing `pendingPreKey` and `pendingKyberPreKey.preKeyId`), yielding `oBug ≠ oClean`
   symbolically without evaluating Kyber-1024 or HKDF!
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.Tier1b.Bug02Witness

open Arm64
open Arm64.Process (bytesOfString initFsState)
open AtomSep (cStringOfBytes)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.MLKEM (Kyber1024EncapsTerminates)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519PubFromSecretRef x25519Ref)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair PrivateKey PublicKey ShaCompress rootCreateChain
)
open CryptoVerification.LibsignalSpqrV1 (spqrV1Init spqrV1Init_eq)
open CryptoVerification.E2E (
  LocalIdentity PEParams PreKeyBundleFields RecordExtras UnreachedPqxdhPrimitives
  djbKey encodeRecordUnderExtras initiateInput initiateKemCoins initiateState initiateTapeLen
  initiatorRecordExtras keyPairOf kyberKey modelPrims ofU8 pqxdhSpqrSession realUnreachedPrims
  toU8 u8Vec vecU8
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome PqParty PqxdhPartyInSpecDomain bundleDir cliProcessInputs coinsFile
  encodeDir fileCapBytes filesOf fsView identityFile identityKeyPairFile observe partyAddress
  partyDirs pqInitInputs pqInitModel pqxdhExpectedOutcome publicBundleOf realCrypto realPEParams
  realPqxdhPrims registrationIdFile sessionFile
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (
  realScalarAdd_len realXeddsaSign_correct
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.ConsumerBridges (x25519Ref_clampScalar)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  topStateTight_init topStateTight_length_le
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainKeyData ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen varintLen_bounds varintLen_eq_encodeVarint_length
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeChainKey encodeChainList encodeChainRaw encodeDelimited encodeDelimited_length
  encodeMessageKeyList encodeOptChain encodeOptChainKey encodeOptPendingKyber
  encodeOptPendingPreKey encodeOptU32 encodePendingKyber encodePendingPreKey encodePrevSessions
  encodeProto3Bytes encodeProto3Bytes_length encodeProto3I32 encodeProto3U32 encodeProto3U64
  encodeRecordStructure encodeSessionStructure encodeVarint_length sessEnc
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  PreKeyBundleData StoresState addressTextBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (spqrInitialStateRes)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  DirValidRead dirGetOpt dirUpsert evalGetIdentityKeyPair evalGetLocalRegId evalLoadSession
  evalPeerIdentity idKeyPairFileBytes identitiesDirBytes regIdFileBytes sessionsDirBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.Coins (coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  handshakeInitPhys handshakeInitSlots initBuildSecrets initBuildSessionState initKemCoins
  initKeyPairFromRaw32 initSpqrParams
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor addrOfParty pqInitInputsFor pqInitInputsFor_partyAddress
  pqInitModelFor pqInitModelFor_eq pqInputsFor pqxdhExpectedOutcomeFor
  pqxdhExpectedOutcomeFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  CommitStoresValid commitStoresEntries totalStoresEntries
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval readBundleData?)
open LibsignalBinary.Proofs.Cli.MainBridge1 (
  FlatTwoTierFiles StoresCommitBounded commitStoresValid_and_fsView dirChangesToFiles
  filesOf_eq_of_flat flatTwoTierFiles_append isFileQueryPathB_iff revLookup_append
  storesChangesToFiles
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  bundleFilesFlat_publicBundle flatTwoTierFiles_pqInputsFor isSameAccountBool_validPair
  normalizePath_encodeDirFor_paths validCliAddress_of_pair validStoreKey_validCliAddr
  validStoreKey_validCliName
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  SessionDataBounded bundleAllValidRead_pqInitFor bundleDataOfFields dirGetOpt_pqInputsFor
  dirValidRead_pqInputsFor publicBundleOf_withinCap_and_parse
  readBundleData?_eq_some_of_parse_publicBundleFor sessionDataBounded_of_parts
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  evalLoadSession_pqInputsFor ext_dirGetOpt_nil ext_dirValidRead_nil keyToBytes32_bytesToKey32
  storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_valid_of_run concreteHrmModelOps defaultHrmModelOps
  pqInputsFor_coins_entry pqInputsFor_files_loadable pqInputs_dirs_loadable
  publicBundle_files_loadable
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open BugInjection.Proofs.Computational.Tier1b.RealCryptoCerts (
  certDh36 certDh36_eq_ref certDh46 certDh46_eq_ref certPk3 certPk3_eq_ref
  certPk4 certPk4_eq_ref certPk6 certPk6_eq_ref certSk3 certSk3_clamped
  certSk4 certSk4_clamped certSk6 certSk6_clamped
)
open BugInjection.Proofs.Computational.Tier1b.Bug09Witness (
  bug09KpkPub bug09KpkSec bug09KpkSec_terminates
)
open BugInjection.Proofs.Computational.Tier1b.WitnessCommon (
  encodeRecordStructure_inj_nil pqParty_sessionless_in_domain vecU8_realXeddsaSignVec
)

/-! ## 1. Mutated `Bug02` Session Builder & Single-Path `CliHrmModelOps` -/

/-- `Bug02` `CliProtocolModelOps`: identical to `cliProtocolOpsWith False False (fun _ _ => False)`
with `allowSetUnack := False` (matching `Bug02`'s stripped `set_unacknowledged_*` atoms and
requiring no `SampleNTT` excuse, MAC verification, or `spqr::recv` contracts). -/
@[expose] noncomputable def bug02ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    allowSampleNttExcuse := False
    allowSignalMsgVerifyMac := False
    spqrRecvTerminates := fun _ _ => False
    allowSetUnack := False }

/-- Closed HRM stack bound for `Bug02`. -/
@[expose] noncomputable def bug02HrmStack : Nat :=
  hrmStackMax bug02ProtocolOps cliStoresSpqrOps

/-- Mutated `ProtoSessionData` written by `Bug02`'s `libsignal_cli_handshake::initiate`:
omits `set_unacknowledged_pre_key_message` (`pendingPreKey := none`) and
`set_unacknowledged_kyber_pre_key_id` (retaining `set_kyber_ciphertext`'s sentinel
`pendingKyberPreKey.preKeyId := 0xffffffff#32`). -/
@[expose] def bug02BuildSessionState (ourIk : IdentityKey) (bundle : PreKeyBundleData)
    (basePub : PublicKey) (sendKp : KeyPair)
    (sendRk : List (BitVec 8)) (recvCk sendCk : ChainKey)
    (pqState kyberCtRaw : List (BitVec 8)) (localRegId : BitVec 32) : ProtoSessionData :=
  { initBuildSessionState ourIk bundle basePub sendKp sendRk recvCk sendCk
      pqState kyberCtRaw localRegId with
    pendingPreKey := none
    pendingKyberPreKey := some { ciphertext := 8#8 :: kyberCtRaw, preKeyId := 0xffffffff#32 } }

/-- Straight-line happy-path domain predicate for `Bug02`'s mutated `initiate`
(`opk = none`, no prior peer identity, no prior session, valid signatures, non-zero DHs,
self-session `false`, terminating ML-KEM-1024 encaps, successful chain/SPQR/serialize). -/
@[expose] def bug02InitDom
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (_lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData) (tape : List (BitVec 8)) : Prop :=
  rName.length ≤ 8180 ∧
  lName.length ≤ 8180 ∧
  bundle.signedPreKeySig.length < 2 ^ 61 ∧
  bundle.kyberPreKeySig.length < 2 ^ 61 ∧
  bundle.kyberPreKeyPublicRaw.length = 1568 ∧
  bundle.preKeyId = none ∧
  bundle.preKeyPublic = none ∧
  DirValidRead entries [] chIdOwn idKeyPairFileBytes ∧
  DirValidRead entries [] chIdOwn regIdFileBytes ∧
  DirValidRead entries identitiesDirBytes chIdPeers rName ∧
  DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev) ∧
  chIdPeers.length ≤ 64 ∧
  chSess.length ≤ 64 ∧
  evalPeerIdentity entries chIdPeers rName = some none ∧
  (∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
    bs = []) ∧
  evalLoadSession sops.sessDec entries chSess rName rDev = some none ∧
  pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize
    bundle.signedPreKeySig = true ∧
  pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw)
    bundle.kyberPreKeySig = true ∧
  Kyber1024EncapsTerminates bundle.kyberPreKeyPublicRaw ∧
  ∃ ourIk ourIdSk localRegId sendRk sendCk pqState serBs,
    evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk) ∧
    evalGetLocalRegId entries chIdOwn = some localRegId ∧
    isSameAccountBool ourIk lName bundle.identityKey rName = false ∧
    let baseKp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
    let tape1 := tape.drop 32
    let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
    let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
    let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
    dh1 ≠ List.replicate 32 0#8 ∧
    dh2 ≠ List.replicate 32 0#8 ∧
    dh3 ≠ List.replicate 32 0#8 ∧
    let (ctBs, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
    let (rk, ck, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
    let sendKp := initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1
      (coinsDraw_fst_length (tape1.drop 128) 32)
    pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey = .ok (sendRk, sendCk) ∧
    spqrInitialStateRes realCrypto.F realPqxdhPrims.K (initSpqrParams pqrKey false) = .ok pqState ∧
    let newSd := bug02BuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk
      pqState ctBs localRegId
    sops.sessSerBounded [] (some newSd) ∧
    sops.sessEnc [] (some newSd) = some serBs

/-- Pure evaluator for `Bug02`'s mutated `libsignal_cli_handshake::initiate` on the happy path. -/
@[expose] noncomputable def bug02InitEval
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (_lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData) (tape : List (BitVec 8)) :
    HrmEval (DirChanges × DirChanges × DirChanges) :=
  match evalGetIdentityKeyPair entries chIdOwn with
  | none => .err
  | some (ourIk, ourIdSk) =>
    let baseKp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
    let tape1 := tape.drop 32
    let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
    let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
    let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
    let (ctBs, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
    let (rk, ck, pqrKey) := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 none ssBs)
    let sendKp := initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1
      (coinsDraw_fst_length (tape1.drop 128) 32)
    match pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey with
    | .error _ => .err
    | .ok (sendRk, sendCk) =>
      match spqrInitialStateRes realCrypto.F realPqxdhPrims.K
          (initSpqrParams pqrKey (isSameAccountBool ourIk lName bundle.identityKey rName)) with
      | .error _ => .err
      | .ok pqState =>
        match evalGetLocalRegId entries chIdOwn with
        | none => .err
        | some localRegId =>
          let newSd := bug02BuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk
            pqState ctBs localRegId
          match sops.sessEnc [] (some newSd) with
          | none => .err
          | some serBs =>
            .ok (chIdOwn, dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize,
              dirUpsert chSess (addressTextBytes rName rDev) serBs)

/-- Single-operation `CliHrmModelOps` for `Bug02`: only `initDom`/`initEval` is active; the 3
unreached operations (`decPrekey`, `enc`, `decSignal`) have vacuous `False` domains. -/
@[expose] noncomputable def bug02Hops : CliHrmModelOps :=
  { defaultHrmModelOps bug02ProtocolOps cliStoresSpqrOps bug02HrmStack with
    initDom := bug02InitDom bug02ProtocolOps cliStoresSpqrOps
    initEval := bug02InitEval bug02ProtocolOps cliStoresSpqrOps
    decPrekeyDom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
    decPrekeyEval := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .err
    encDom := fun _ _ _ _ _ _ _ _ _ _ => False
    encEval := fun _ _ _ _ _ _ _ _ _ _ => .err
    decSignalDom := fun _ _ _ _ _ _ _ _ _ _ => False
    decSignalEval := fun _ _ _ _ _ _ _ _ _ _ => .err }

/-! ## 2. Concrete Zero-`rfl_kernel` Initiator Witness -/

/-- Sessionless initiator Alice (`certSk4`, `regId := 1111#32`, no prekeys). -/
@[expose] def bug02StA0 : PqParty :=
  { party := .A
    me := { idPriv := certSk4, regId := 1111#32 }
    peerId := none
    session := none
    signed := []
    oneTime := []
    kyberOneTime := []
    kyberLastResort := [] }

/-- Concrete `UnreachedPqxdhPrimitives` fixing real Curve25519/XEdDSA. -/
@[expose] noncomputable def bug02X : UnreachedPqxdhPrimitives :=
  realUnreachedPrims (fun _ => ([], []))

/-- Valid XEdDSA signature by Bob (`certSk6`) over Bob's SPK (`certPk6`). -/
@[expose] def bug02SpkSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec certSk6 (djbKey certPk6) (List.Vector.replicate 64 0#8)

/-- Valid XEdDSA signature by Bob (`certSk6`) over Bob's all-zero Kyber-1024 PK (`bug09KpkPub`). -/
@[expose] def bug02KpkSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec certSk6 (kyberKey bug09KpkPub) (List.Vector.replicate 64 0#8)

/-- Valid responder pre-key bundle for Bob (`opk := none`, `kpkPub := bug09KpkPub`). -/
@[expose] def bug02Bundle : PreKeyBundleFields :=
  { regId := 2222#32
    idPub := certPk6
    spkId := 7#32
    spkPub := certPk6
    spkSig := bug02SpkSig
    opk := none
    kpkId := 9#32
    kpkPub := bug09KpkPub
    kpkSig := bug02KpkSig }

/-- 192-byte initiator coin tape (`baseSk = certSk3`, `kemCoins = 0^32`, `sendSk = certSk3`). -/
@[expose] def bug02Tape : List.Vector (BitVec 8) initiateTapeLen :=
  ⟨certSk3.toList ++ List.replicate 128 0#8 ++ certSk3.toList, by
    simp [initiateTapeLen]⟩

/-- Concrete `init` CLI input for `Bug02`. -/
@[expose] noncomputable def bug02InitInp : Inputs :=
  pqInitInputs realPEParams bug02StA0 bug02Bundle bug02Tape

/-! ## 3. Pure Cryptographic & Length Lemmas (Zero `rfl_kernel`) -/

/-- `Kyber1024EncapsTerminates bug09KpkPub.toList` follows directly from
`Bug09Witness.bug09KpkSec_terminates` because both extract the same `ρ = 0^32` seed. -/
theorem bug02KpkPub_terminates : Kyber1024EncapsTerminates bug09KpkPub.toList := by
  have hdec := bug09KpkSec_terminates
  unfold CryptoGames.MLKEM.Kyber1024DecapsTerminates at hdec
  unfold Kyber1024EncapsTerminates
  have h1 : (bug09KpkSec.toList.drop 3072).take 32 = List.replicate 32 0#8 := by
    change ((List.replicate 3168 0#8).drop 3072).take 32 = List.replicate 32 0#8
    rw [List.drop_replicate, List.take_replicate]; rfl
  have h2 : (bug09KpkPub.toList.drop 1536).take 32 = List.replicate 32 0#8 := by
    change ((List.replicate 1568 0#8).drop 1536).take 32 = List.replicate 32 0#8
    rw [List.drop_replicate, List.take_replicate]; rfl
  rw [h1] at hdec
  rw [h2]
  exact hdec

private theorem bug02X_sigPkGen_certSk6 :
    bug02X.sigPkGen (vecU8 certSk6) = vecU8 certPk6 := by
  change vecU8 (x25519PubFromSecretRef (clampScalar (u8Vec 32 (vecU8 certSk6)))) = vecU8 certPk6
  have hu : u8Vec 32 (vecU8 certSk6) = certSk6 := by
    apply List.Vector.eq
    have hcomp : (UInt8.toBitVec ∘ UInt8.ofBitVec) = id := funext fun b => rfl
    simp [u8Vec, CryptoVerification.E2E.fitVec, List.Vector.toList, ofU8, vecU8, toU8, hcomp]
  rw [hu, certSk6_clamped, certPk6_eq_ref]

private theorem bug02_sigVerify_spk :
    (modelPrims bug02X realPEParams).sigVerify
      (vecU8 certPk6) (SignalPqxdh.encodeEC (vecU8 certPk6)) (vecU8 bug02SpkSig) = true := by
  have hpk : (realUnreachedPrims (fun _ => ([], []))).sigPkGen (vecU8 certSk6) = vecU8 certPk6 :=
    bug02X_sigPkGen_certSk6
  have hec : SignalPqxdh.encodeEC (vecU8 certPk6) = toU8 (djbKey certPk6) := rfl
  rw [hec, ← hpk, bug02SpkSig, vecU8_realXeddsaSignVec]
  exact realXeddsaSign_correct (fun _ => ([], [])) _ _ _

private theorem bug02_sigVerify_kpk :
    (modelPrims bug02X realPEParams).sigVerify
      (vecU8 certPk6) (SignalPqxdh.encodeKEM (vecU8 bug09KpkPub)) (vecU8 bug02KpkSig) = true := by
  have hpk : (realUnreachedPrims (fun _ => ([], []))).sigPkGen (vecU8 certSk6) = vecU8 certPk6 :=
    bug02X_sigPkGen_certSk6
  have hkem : SignalPqxdh.encodeKEM (vecU8 bug09KpkPub) = toU8 (kyberKey bug09KpkPub) := rfl
  rw [hkem, ← hpk, bug02KpkSig, vecU8_realXeddsaSignVec]
  exact realXeddsaSign_correct (fun _ => ([], [])) _ _ _

private theorem certDh36_ne_zero : certDh36.toList ≠ List.replicate 32 0#8 := by decide
private theorem certDh46_ne_zero : certDh46.toList ≠ List.replicate 32 0#8 := by decide

private theorem sessionDataBounded_init_pair (ourIk : IdentityKey) (bundle : PreKeyBundleData)
    (basePub : PublicKey) (sendKp : KeyPair) (sendRk : List (BitVec 8))
    (recvCk sendCk : ChainKey) (pqState ctBs : List (BitVec 8)) (localRegId : BitVec 32)
    (hrk : sendRk.length = 32) (hpq : pqState.length ≤ 286196) (hct : ctBs.length = 1568) :
    SessionDataBounded (bug02BuildSessionState ourIk bundle basePub sendKp sendRk recvCk sendCk
      pqState ctBs localRegId) ∧
    SessionDataBounded (initBuildSessionState ourIk bundle basePub sendKp sendRk recvCk sendCk
      pqState ctBs localRegId) := by
  have hmk (sd : ProtoSessionData)
      (h1 : sd.localIdentityPublic.length = 33) (h2 : sd.remoteIdentityPublic.length = 33)
      (h3 : sd.rootKey.length = 32) (h4 : sd.aliceBaseKey.length = 33)
      (h5 : sd.pqRatchetState.length ≤ 286196)
      (h6 : sd.senderChain = some ⟨sendKp.publicKey.serialize, sendKp.privateKey.bytes.toList,
        [], some (.ofChainKey sendCk)⟩)
      (h7 : sd.receiverChains = [.ofReceiverChain ⟨bundle.signedPreKeyPublic, some recvCk, []⟩])
      (h8 : ∀ p, sd.pendingPreKey = some p → p.baseKey.length = 33)
      (h9 : ∀ k, sd.pendingKyberPreKey = some k → k.ciphertext.length = 1569) :
      SessionDataBounded sd :=
    sessionDataBounded_of_parts ⟨h1, h2, h3, h4, h5, fun sc hsc => by
      rw [h6] at hsc; injection hsc with hsc'; subst hsc'
      exact ⟨Or.inr (by simp [PublicKey.serialize]), Or.inr sendKp.privateKey.bytes.toList_length,
        fun ck hck => by injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32], rfl⟩,
      ⟨[⟨bundle.signedPreKeyPublic, some recvCk, []⟩], h7, ⟨by simp, fun rc hrc => by
        rw [List.mem_singleton] at hrc; subst hrc; exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩⟩⟩, h8, h9⟩
  exact ⟨hmk _ (by simp [bug02BuildSessionState, initBuildSessionState, IdentityKey.serialize, PublicKey.serialize])
      (by simp [bug02BuildSessionState, initBuildSessionState, IdentityKey.serialize, PublicKey.serialize])
      hrk (by simp [bug02BuildSessionState, initBuildSessionState, PublicKey.serialize]) hpq rfl rfl
      (fun _ h => by dsimp only [bug02BuildSessionState] at h; cases h)
      (fun k hk => by dsimp only [bug02BuildSessionState] at hk; injection hk with hk'; subst hk'; simp [hct]),
    hmk _ (by simp [initBuildSessionState, IdentityKey.serialize, PublicKey.serialize])
      (by simp [initBuildSessionState, IdentityKey.serialize, PublicKey.serialize])
      hrk (by simp [initBuildSessionState, PublicKey.serialize]) hpq rfl rfl
      (fun p hp => by dsimp only [initBuildSessionState] at hp; injection hp with hp'; subst hp'; simp [PublicKey.serialize])
      (fun k hk => by dsimp only [initBuildSessionState] at hk; injection hk with hk'; subst hk'; simp [hct])⟩

/-! ## 4. Domain Validity & `cliExecPre` / `cliExecEval ≠ pqxdhExpectedOutcome` -/

theorem bug02_stA0_in_domain : PqxdhPartyInSpecDomain realPEParams bug02StA0 :=
  pqParty_sessionless_in_domain .A { idPriv := certSk4, regId := 1111#32 }

private theorem bug02_commit_and_session_fsView (serBs : List (BitVec 8))
    (hser_len : serBs.length ≤ FS_SAFE_MAX_FILESIZE) :
    let pi := cliProcessInputs bug02InitInp
    let peerAddr := partyAddress .B
    let stStores : StoresState :=
      { identityOwn := [], signed := [], kyberOneTime := [], kyberLastResort := [],
        oneTime := [], pubDir := [],
        identityPeers := [(bytesOfString peerAddr.name, (⟨⟨certPk6⟩⟩ : IdentityKey).publicKey.serialize)],
        sessions := [(addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device), serBs)] }
    CommitStoresValid (initFsState pi).entries stStores ∧
    fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores }
      (sessionFile peerAddr) = some serBs := by
  intro pi peerAddr stStores
  have hpair := validAddressPair_partyAddress
  have hpeer : LibsignalBinary.Proofs.Cli.AddressParamDefs.ValidCliAddress peerAddr :=
    validCliAddress_of_pair hpair .B
  have hflat_b := bundleFilesFlat_publicBundle bug02Bundle
  have hdirs : pi.dirs = partyDirs ++ [bundleDir] := rfl
  have hflat : FlatTwoTierFiles pi.files :=
    flatTwoTierFiles_pqInputsFor realPEParams hpair bug02StA0 (.init peerAddr bundleDir)
      hflat_b bug02Tape.toList []
  have hbnd : StoresCommitBounded stStores :=
    ⟨rfl, rfl, rfl,
     by simp [totalStoresEntries, stStores],
     fun kv hkv => by
       rw [List.mem_singleton] at hkv; subst hkv
       exact ⟨validStoreKey_validCliName hpeer, by
         unfold PublicKey.serialize FS_SAFE_MAX_FILESIZE; simp⟩,
     nofun, nofun, nofun,
     fun kv hkv => by
       rw [List.mem_singleton] at hkv; subst hkv
       exact ⟨validStoreKey_validCliAddr hpeer, hser_len⟩⟩
  obtain ⟨hcv, hflat_ch, hfs⟩ := commitStoresValid_and_fsView hdirs (by simp) hflat hbnd
  refine ⟨hcv, ?_⟩
  have hflat_lhs := flatTwoTierFiles_append hflat hflat_ch
  have hp0 := normalizePath_encodeDirFor_paths hpeer 0#32
  have hn_se : normalizePath
      (cStringOfBytes (LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath
        LibsignalBinary.Proofs.Cli.StoresDefs.sessionsDirBytes
        (addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)))) =
      ["sessions", peerAddr.text] := by
    have hs := LibsignalBinary.Proofs.Cli.MainBridge1.cStringOfBytes_static
    have vd_se := LibsignalBinary.Proofs.Cli.MainBridge1.validComp_storeDirs.2.1
    show normalizePath (cStringOfBytes (LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes _ _)) = _
    rw [LibsignalBinary.Proofs.Cli.MainBridge2.addressTextBytes_validCliAddress hpeer,
        LibsignalBinary.Proofs.Cli.MainBridge1.cStringOfBytes_pathBytes, hs.2.2.2.2.2.1,
        LibsignalBinary.Proofs.Cli.AddressParamDefs.cStringOfBytes_validCliAddress hpeer]
    exact LibsignalBinary.Proofs.Cli.MainBridge1.normalizePath_pair vd_se
      (LibsignalBinary.Proofs.Cli.MainBridge2.validComp_validCliAddressText_mb hpeer)
  rw [hfs, filesOf_eq_of_flat hflat_lhs (sessionFile peerAddr), hp0.2.2.2.2.2.1]
  have hns : ["sessions", peerAddr.text] ∉
      CryptoVerification.SignalSession.stdioPaths.map normalizePath := fun hm =>
    (by decide : ∀ q ∈ CryptoVerification.SignalSession.stdioPaths.map normalizePath,
      q.head? ≠ some "sessions") _ hm rfl
  have hfq : LibsignalBinary.Proofs.Cli.MainBridge1.isFileQueryPathB ["sessions", peerAddr.text] = true :=
    (isFileQueryPathB_iff _).mpr ⟨by simp, fun _ _ he => by simp at he, fun _ he => by
      injection he with h1 _; revert h1; decide⟩
  simp only [hns, ↓reduceIte, hfq, revLookup_append]
  unfold storesChangesToFiles
  dsimp only [stStores]
  simp [dirChangesToFiles, LibsignalBinary.Proofs.Cli.MainBridge1.revLookup, hn_se]

private theorem bug02_init_crypto_witness :
    let fs0 := initFsState (cliProcessInputs bug02InitInp)
    let bd := bundleDataOfFields bug02Bundle (BitVec.ofNat 8 (partyAddress .B).device)
    ∃ newSdBug newSdClean : ProtoSessionData,
      bug02InitDom bug02ProtocolOps cliStoresSpqrOps fs0.entries
        (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
        (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
        [] [] [] bd bug02Tape.toList ∧
      bug02InitEval bug02ProtocolOps cliStoresSpqrOps fs0.entries
        (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
        (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
        [] [] [] bd bug02Tape.toList =
        .ok ([], [(bytesOfString (partyAddress .B).name, bd.identityKey.publicKey.serialize)],
          [(addressTextBytes (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device),
            encodeRecordStructure [] (some newSdBug))]) ∧
      LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitEval
        realCrypto.F realPqxdhPrims.K cliProtocolOps cliStoresSpqrOps fs0.entries
        (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
        (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
        [] [] [] bd bug02Tape.toList =
        .ok ([], [(bytesOfString (partyAddress .B).name, bd.identityKey.publicKey.serialize)],
          [(addressTextBytes (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device),
            encodeRecordStructure [] (some newSdClean))]) ∧
      encodeRecordStructure [] (some newSdBug) ≠ encodeRecordStructure [] (some newSdClean) ∧
      (encodeRecordStructure [] (some newSdBug)).length ≤ FS_SAFE_MAX_FILESIZE ∧
      (encodeRecordStructure [] (some newSdClean)).length ≤ FS_SAFE_MAX_FILESIZE := by
  intro fs0 bd
  let cmd := Cmd.init (partyAddress .B) bundleDir
  have hpair := validAddressPair_partyAddress
  have hdomF : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) bug02StA0 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug02_stA0_in_domain
  have hflat_b := bundleFilesFlat_publicBundle bug02Bundle
  have hfs0 :
      initFsState (cliProcessInputs (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B)
        bug02StA0 cmd
        (CryptoVerification.SignalSession.PublicBundle.files bundleDir (publicBundleOf bug02Bundle))
        bug02Tape.toList [])) = fs0 :=
    congrArg (fun x => initFsState (cliProcessInputs x))
      (pqInitInputsFor_partyAddress realPEParams bug02StA0 bug02Bundle bug02Tape)
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug02StA0)
    (cmd := cmd) (coins := bug02Tape.toList) (stdin := []) hpair (by simp [cmd]) hflat_b
  have hst_ev := storesEval_pqInputsFor hpair hdomF (cmd := cmd) (coins := bug02Tape.toList)
    (stdin := []) (by simp [cmd]) hflat_b
  have hload := evalLoadSession_pqInputsFor cliProtocolFullLawsFor_holds hpair hdomF
    (cmd := cmd) (coins := bug02Tape.toList) (stdin := []) (by simp [cmd]) hflat_b
  have hdget := dirGetOpt_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug02StA0)
    (cmd := cmd) (coins := bug02Tape.toList) (stdin := []) hpair hdomF (by simp [cmd]) hflat_b
  dsimp only at hdvr hst_ev hload hdget
  rw [hfs0] at hdvr hst_ev hload hdget
  dsimp only [addrOfParty, bug02StA0, Party.other] at hst_ev hload hdget
  have ht192 : bug02Tape.toList.length = 192 := bug02Tape.toList_length
  have hdraw1 : (coinsDraw bug02Tape.toList 32).1 = certSk3.toList := by
    unfold coinsDraw bug02Tape
    simp [certSk3.toList_length]
  have hkp3 : keyPairOf realCrypto certSk3 = ⟨⟨certPk3⟩, ⟨certSk3⟩⟩ := by
    unfold keyPairOf realCrypto; dsimp only; rw [certSk3_clamped, certPk3_eq_ref]
  have hkp4 : keyPairOf realCrypto certSk4 = ⟨⟨certPk4⟩, ⟨certSk4⟩⟩ := by
    unfold keyPairOf realCrypto; dsimp only; rw [certSk4_clamped, certPk4_eq_ref]
  have hbase_kp : initKeyPairFromRaw32 (coinsDraw bug02Tape.toList 32).1
      (coinsDraw_fst_length bug02Tape.toList 32) = ⟨⟨certPk3⟩, ⟨certSk3⟩⟩ := by
    rw [← hkp3]
    apply congrArg (keyPairOf realCrypto)
    exact Subtype.ext hdraw1
  have hdraw2 : (coinsDraw ((bug02Tape.toList.drop 32).drop 128) 32).1 = certSk3.toList := by
    unfold coinsDraw bug02Tape
    simp [certSk3.toList_length]
  have hsend_kp : initKeyPairFromRaw32 (coinsDraw ((bug02Tape.toList.drop 32).drop 128) 32).1
      (coinsDraw_fst_length ((bug02Tape.toList.drop 32).drop 128) 32) = ⟨⟨certPk3⟩, ⟨certSk3⟩⟩ := by
    rw [← hkp3]
    apply congrArg (keyPairOf realCrypto)
    exact Subtype.ext hdraw2
  dsimp only [realPEParams] at hst_ev
  rw [hkp4] at hst_ev
  have hdh1 : (x25519Ref certSk4 bd.signedPreKeyPublic.bytes).toList = certDh46.toList :=
    congrArg List.Vector.toList certDh46_eq_ref
  have hdh2 : (x25519Ref certSk3 bd.identityKey.publicKey.bytes).toList = certDh36.toList :=
    congrArg List.Vector.toList certDh36_eq_ref
  have hdh3 : (x25519Ref certSk3 bd.signedPreKeyPublic.bytes).toList = certDh36.toList :=
    congrArg List.Vector.toList certDh36_eq_ref
  have hic_len : (initKemCoins (bug02Tape.toList.drop 32)).length = 32 := by simp [initKemCoins]
  obtain ⟨kemCt, kemSs, hkem_def⟩ :
      ∃ ct ss, realPqxdhPrims.encaps bug09KpkPub
        ⟨initKemCoins (bug02Tape.toList.drop 32), hic_len⟩ = (ct, ss) :=
    ⟨_, _, Prod.mk.eta.symm⟩
  have hkem_eq : bug02ProtocolOps.kyberEncaps bd.kyberPreKeyPublicRaw
      (initKemCoins (bug02Tape.toList.drop 32)) = (kemCt.toList, kemSs.toList) := by
    change cliProtocolOps.kyberEncaps bug09KpkPub.toList _ = _
    rw [cliProtocolFullLawsFor_holds.kyberEncaps_eq bug09KpkPub.toList _ bug09KpkPub.toList_length hic_len]
    change ((realPqxdhPrims.encaps bug09KpkPub
      ⟨initKemCoins (bug02Tape.toList.drop 32), hic_len⟩).1.toList,
      (realPqxdhPrims.encaps bug09KpkPub
      ⟨initKemCoins (bug02Tape.toList.drop 32), hic_len⟩).2.toList) = _
    rw [hkem_def]
  set secretsBs := initBuildSecrets certDh46.toList certDh36.toList certDh36.toList none kemSs.toList
  obtain ⟨dk, hdk_def⟩ : ∃ d, (modelPrims bug02X realPEParams).hkdfDerive96 (toU8 secretsBs) = d :=
    ⟨_, rfl⟩
  have hdk_eq : bug02ProtocolOps.deriveKeys secretsBs =
      (ofU8 dk.rootKey, ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩, ofU8 dk.pqrKey) := by
    rw [← hdk_def]
    exact cliProtocolFullLawsFor_holds.deriveKeys_eq bug02X secretsBs
  have hdk_lens : (ofU8 dk.rootKey).length = 32 ∧ (ofU8 dk.pqrKey).length = 32 := by
    have h := LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhDeriveKeys_lengths realCrypto.F secretsBs
    change (bug02ProtocolOps.deriveKeys secretsBs).1.length = 32 ∧ _ ∧
      (bug02ProtocolOps.deriveKeys secretsBs).2.2.length = 32 at h
    rw [hdk_eq] at h
    exact ⟨h.1, h.2.2⟩
  dsimp only [secretsBs] at hdk_eq
  set rk0 := bytesToKey32 (ofU8 dk.rootKey)
  have hcc_ok : ∃ sendRk sendCk,
      rootCreateChain realCrypto rk0 ⟨certPk6⟩ ⟨certSk3⟩ = .ok (sendRk, sendCk) := by
    unfold rootCreateChain CryptoGames.Ratchet.createChain
    have hx : realCrypto.X (clampScalar certSk3) certPk6 = certDh36 := by
      change x25519Ref (clampScalar certSk3) certPk6 = certDh36
      rw [certSk3_clamped]; exact certDh36_eq_ref
    rw [hx, ite_eq_right (fun h => absurd h certDh36_ne_zero)]
    exact ⟨_, _, rfl⟩
  obtain ⟨sendRkKey, sendCk, hcc_model⟩ := hcc_ok
  have hbd_ik : bd.identityKey = ⟨⟨certPk6⟩⟩ := rfl
  have hbd_spk : bd.signedPreKeyPublic = ⟨certPk6⟩ := rfl
  have hbd_spksig : bd.signedPreKeySig = bug02SpkSig.toList := rfl
  have hbd_kpk : bd.kyberPreKeyPublicRaw = bug09KpkPub.toList := rfl
  have hbd_kpksig : bd.kyberPreKeySig = bug02KpkSig.toList := rfl
  have hcc_cli : bug02ProtocolOps.createChainEval (ofU8 dk.rootKey) bd.signedPreKeyPublic ⟨certSk3⟩ =
      .ok (keyToBytes32 sendRkKey, sendCk) := by
    rw [hbd_spk]
    have h := cliProtocolFullLawsFor_holds.createChainEval_eq rk0 ⟨certPk6⟩ ⟨certSk3⟩
    rw [keyToBytes32_bytesToKey32 hdk_lens.1] at h
    unfold bug02ProtocolOps
    dsimp only
    rw [h, hcc_model]
    rfl
  obtain ⟨pqState, hspqr_ok, hspqr_eq, _⟩ :=
    spqrV1Init_eq realCrypto.F realPqxdhPrims.K .a2b (bytesToKey32 (ofU8 dk.pqrKey))
  have hspqr_cli : spqrInitialStateRes realCrypto.F realPqxdhPrims.K
      (initSpqrParams (ofU8 dk.pqrKey) false) = .ok pqState := by
    have hpar : initSpqrParams (ofU8 dk.pqrKey) false =
        CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams false .a2b
          (bytesToKey32 (ofU8 dk.pqrKey)) := by
      unfold initSpqrParams CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams
        CryptoVerification.LibsignalSpqrV1.libsignalChainParams
        CryptoVerification.LibsignalSpqrV1.Direction.ofSpqrDirection
      simp [keyToBytes32_bytesToKey32 hdk_lens.2]
    rw [hpar]
    unfold spqrInitialStateRes
    rw [hspqr_ok]
  have hpq_len : pqState.length ≤ 286196 := by
    rw [← hspqr_eq]
    exact topStateTight_length_le _ _ (topStateTight_init realCrypto.F realPqxdhPrims.K .a2b _)
  set ourIk : IdentityKey := ⟨⟨certPk4⟩⟩
  set newSdBug := bug02BuildSessionState ourIk bd ⟨certPk3⟩ ⟨⟨certPk3⟩, ⟨certSk3⟩⟩
    (keyToBytes32 sendRkKey) ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩ sendCk pqState kemCt.toList 1111#32
  set newSdClean := initBuildSessionState ourIk bd ⟨certPk3⟩ ⟨⟨certPk3⟩, ⟨certSk3⟩⟩
    (keyToBytes32 sendRkKey) ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩ sendCk pqState kemCt.toList 1111#32
  obtain ⟨hb_bug, hb_clean⟩ := sessionDataBounded_init_pair ourIk bd ⟨certPk3⟩ ⟨⟨certPk3⟩, ⟨certSk3⟩⟩
    (keyToBytes32 sendRkKey) ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩ sendCk pqState kemCt.toList 1111#32
    (by simp [keyToBytes32]) hpq_len kemCt.toList_length
  have hser_bnd_bug : cliStoresSpqrOps.sessSerBounded [] (some newSdBug) :=
    cliProtocolFullLawsFor_holds.sessSerBounded_of_bounded [] newSdBug (by simp) nofun hb_bug
  have hser_bnd_clean : cliStoresSpqrOps.sessSerBounded [] (some newSdClean) :=
    cliProtocolFullLawsFor_holds.sessSerBounded_of_bounded [] newSdClean (by simp) nofun hb_clean
  have hser_enc_bug : cliStoresSpqrOps.sessEnc [] (some newSdBug) =
      some (encodeRecordStructure [] (some newSdBug)) := rfl
  have hrec_ne : encodeRecordStructure [] (some newSdBug) ≠ encodeRecordStructure [] (some newSdClean) :=
    fun heq => by
      have hpp := congrArg ProtoSessionData.pendingPreKey (encodeRecordStructure_inj_nil hb_bug hb_clean heq)
      dsimp only [newSdBug, newSdClean, bug02BuildSessionState, initBuildSessionState] at hpp; cases hpp
  have hsig1 : bug02ProtocolOps.sigVerify bd.identityKey.publicKey bd.signedPreKeyPublic.serialize
      bd.signedPreKeySig = true := by
    rw [hbd_ik, hbd_spk, hbd_spksig]
    have h := cliProtocolFullLawsFor_holds.sigVerify_eq bug02X ⟨certPk6⟩
      (PublicKey.serialize ⟨certPk6⟩) bug02SpkSig.toList (by simp [PublicKey.serialize])
    unfold bug02ProtocolOps; dsimp only
    rw [h]
    exact bug02_sigVerify_spk
  have hsig2 : bug02ProtocolOps.sigVerify bd.identityKey.publicKey (8#8 :: bd.kyberPreKeyPublicRaw)
      bd.kyberPreKeySig = true := by
    rw [hbd_ik, hbd_kpk, hbd_kpksig]
    have h := cliProtocolFullLawsFor_holds.sigVerify_eq bug02X ⟨certPk6⟩
      (8#8 :: bug09KpkPub.toList) bug02KpkSig.toList (by simp)
    unfold bug02ProtocolOps; dsimp only
    rw [h]
    exact bug02_sigVerify_kpk
  have hsame_false : isSameAccountBool ourIk (bytesOfString (partyAddress .A).name)
      bd.identityKey (bytesOfString (partyAddress .B).name) = false :=
    isSameAccountBool_validPair hpair .A ourIk bd.identityKey
  have hdom_init : bug02InitDom bug02ProtocolOps cliStoresSpqrOps fs0.entries
      (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
      (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
      [] [] [] bd bug02Tape.toList := by
    refine ⟨by decide, by decide,
      by rw [hbd_spksig, bug02SpkSig.toList_length]; decide,
      by rw [hbd_kpksig, bug02KpkSig.toList_length]; decide,
      bug09KpkPub.toList_length, rfl, rfl,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.1 [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.1 [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by decide, by decide, hst_ev.2.2.2.1, ?_, ?_, hsig1, hsig2, bug02KpkPub_terminates,
      ourIk, ⟨certSk4⟩, 1111#32, keyToBytes32 sendRkKey, sendCk,
      pqState, encodeRecordStructure [] (some newSdBug),
      hst_ev.2.1, hst_ev.2.2.1, hsame_false, ?_⟩
    · intro bs hbs
      rw [ext_dirGetOpt_nil] at hbs
      change LibsignalBinary.Proofs.Cli.StoresDefs.dirGetOpt _
        LibsignalBinary.Proofs.Cli.StoresDefs.sessionsDirBytes [] _ = some bs at hbs
      rw [hdget.2.2.2.2.1] at hbs
      injection hbs with h'; exact h'.symm
    · rw [hload]; rfl
    · dsimp only
      rw [hbase_kp, hdh1, hdh2, hdh3]
      simp only [hkem_eq, hdk_eq]
      rw [hsend_kp]
      refine ⟨certDh46_ne_zero, certDh36_ne_zero, certDh36_ne_zero,
        hcc_cli, hspqr_cli, hser_bnd_bug, hser_enc_bug⟩
  have hev_init : bug02InitEval bug02ProtocolOps cliStoresSpqrOps fs0.entries
      (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
      (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
      [] [] [] bd bug02Tape.toList =
      .ok ([], [(bytesOfString (partyAddress .B).name, bd.identityKey.publicKey.serialize)],
        [(addressTextBytes (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device),
          encodeRecordStructure [] (some newSdBug))]) := by
    unfold bug02InitEval
    rw [hst_ev.2.1]; dsimp only
    rw [hbase_kp, hdh1, hdh2, hdh3]
    simp only [hkem_eq, hdk_eq]
    rw [hsend_kp, hcc_cli, hsame_false, hspqr_cli, hst_ev.2.2.1]; rfl
  have hbd_pk : bd.preKeyPublic = none := rfl
  have hclean_ev :
      LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitEval
        realCrypto.F realPqxdhPrims.K cliProtocolOps cliStoresSpqrOps fs0.entries
        (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
        (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
        [] [] [] bd bug02Tape.toList =
      .ok ([], [(bytesOfString (partyAddress .B).name, bd.identityKey.publicKey.serialize)],
        [(addressTextBytes (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device),
          encodeRecordStructure [] (some newSdClean))]) := by
    unfold LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitEval
    dsimp only [bug02ProtocolOps] at hsig1 hsig2 hkem_eq hdk_eq hcc_cli
    rw [hst_ev.2.2.2.1]; dsimp only
    rw [hsig1, hsig2]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hload]; dsimp only
    rw [hst_ev.2.1]; dsimp only
    rw [hbase_kp, hdh1, hdh2, hdh3, hsame_false, hbd_pk]
    simp only [show (certDh46.toList == List.replicate 32 0#8) = false by decide,
      show (certDh36.toList == List.replicate 32 0#8) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [show (bd.kyberPreKeyPublicRaw.length != 1568) = false by
      rw [hbd_kpk]; simp [bug09KpkPub.toList_length]]
    simp only [Bool.false_eq_true, ↓reduceIte, hkem_eq, hdk_eq]
    rw [hsend_kp, hcc_cli, hspqr_cli, hst_ev.2.2.1]
    rfl
  have hbug_rec_len : (encodeRecordStructure [] (some newSdBug)).length ≤ FS_SAFE_MAX_FILESIZE := by
    have h := hser_bnd_bug.2.2.2.1; unfold LibsignalBinary.Proofs.Protocol.SessionRecord1.FILE_CAP at h
    unfold FS_SAFE_MAX_FILESIZE; omega
  have hclean_rec_len : (encodeRecordStructure [] (some newSdClean)).length ≤ FS_SAFE_MAX_FILESIZE := by
    have h := hser_bnd_clean.2.2.2.1; unfold LibsignalBinary.Proofs.Protocol.SessionRecord1.FILE_CAP at h
    unfold FS_SAFE_MAX_FILESIZE; omega
  exact ⟨newSdBug, newSdClean, hdom_init, hev_init, hclean_ev, hrec_ne, hbug_rec_len, hclean_rec_len⟩

private theorem bug02_clean_exec_eq_expected :
    let fs0 := initFsState (cliProcessInputs bug02InitInp)
    let cmd := Cmd.init (partyAddress .B) bundleDir
    cliExecEval (cliRunEval (concreteHrmModelOps cliProtocolOps cliStoresSpqrOps 0 0 (fun _ => 0) (fun _ => 0) 0))
      cmd fs0 bug02Tape.toList [] =
      pqxdhExpectedOutcome realPEParams bug02InitInp
        (pqInitModel bug02X realPEParams bug02StA0 bug02Bundle bug02Tape) := by
  have hpair := validAddressPair_partyAddress
  have hdomF : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) bug02StA0 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug02_stA0_in_domain
  have hflat_b := bundleFilesFlat_publicBundle bug02Bundle
  obtain ⟨hcap_b, hparse_b⟩ := publicBundleOf_withinCap_and_parse bug02Bundle
  have h := (LibsignalBinary.Proofs.Cli.MainBridge8.cliExec_initFiles_for
    cliProtocolFullLawsFor_holds 0 0 (fun _ => 0) (fun _ => 0) 0
    bug02X hpair hdomF rfl hflat_b hcap_b hparse_b bug02Tape).2
  dsimp only [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInitInputsFRawFor] at h
  have hpi : pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) bug02StA0
      (Cmd.init (addrOfParty (partyAddress .A) (partyAddress .B) bug02StA0.party.other) bundleDir)
      (CryptoVerification.SignalSession.PublicBundle.files bundleDir (publicBundleOf bug02Bundle))
      bug02Tape.toList [] = bug02InitInp :=
    pqInitInputsFor_partyAddress realPEParams bug02StA0 bug02Bundle bug02Tape
  rw [hpi, pqxdhExpectedOutcomeFor_partyAddress, pqInitModelFor_eq] at h
  exact h

private theorem bug02_init_eval_and_ne_abstract
    (fs0 : Arm64.FsState) (tape : List (BitVec 8))
    (bd : PreKeyBundleData)
    (peerIkBs serBug serClean : List (BitVec 8)) (expOut : Outcome)
    (ht192 : tape.length = 192)
    (hdvr1 : DirValidRead fs0.entries [] []
      LibsignalBinary.Proofs.Cli.MainRunDefs.addressFileBytes)
    (hres : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? fs0.entries [] =
      some (bytesOfString (partyAddress .A).name, BitVec.ofNat 8 (partyAddress .A).device))
    (hb_all : LibsignalBinary.Proofs.Cli.MainRunDefs.BundleAllValidRead fs0.entries
      (bytesOfString bundleDir))
    (hrd : readBundleData? fs0.entries
      (bytesOfString bundleDir) (BitVec.ofNat 8 (partyAddress .B).device) = some bd)
    (hdom_init : bug02InitDom bug02ProtocolOps cliStoresSpqrOps fs0.entries
      (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
      (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
      [] [] [] bd tape)
    (hev_init : bug02InitEval bug02ProtocolOps cliStoresSpqrOps fs0.entries
      (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
      (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
      [] [] [] bd tape =
      .ok ([], [(bytesOfString (partyAddress .B).name, peerIkBs)],
        [(addressTextBytes (bytesOfString (partyAddress .B).name)
          (BitVec.ofNat 8 (partyAddress .B).device), serBug)]))
    (hclean_ev : LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitEval
      realCrypto.F realPqxdhPrims.K cliProtocolOps cliStoresSpqrOps fs0.entries
      (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
      (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
      [] [] [] bd tape =
      .ok ([], [(bytesOfString (partyAddress .B).name, peerIkBs)],
        [(addressTextBytes (bytesOfString (partyAddress .B).name)
          (BitVec.ofNat 8 (partyAddress .B).device), serClean)]))
    (hcomm : CommitStoresValid fs0.entries
        { identityPeers := [(bytesOfString (partyAddress .B).name, peerIkBs)],
          sessions := [(addressTextBytes (bytesOfString (partyAddress .B).name)
            (BitVec.ofNat 8 (partyAddress .B).device), serBug)] } ∧
      fsView
        { entries := commitStoresEntries fs0.entries
            { identityPeers := [(bytesOfString (partyAddress .B).name, peerIkBs)],
              sessions := [(addressTextBytes (bytesOfString (partyAddress .B).name)
                (BitVec.ofNat 8 (partyAddress .B).device), serBug)] },
          stdin := fs0.stdin, fds := fs0.fds }
        (sessionFile (partyAddress .B)) = some serBug)
    (hclean_fs : fsView
        { entries := commitStoresEntries fs0.entries
            { identityPeers := [(bytesOfString (partyAddress .B).name, peerIkBs)],
              sessions := [(addressTextBytes (bytesOfString (partyAddress .B).name)
                (BitVec.ofNat 8 (partyAddress .B).device), serClean)] },
          stdin := fs0.stdin, fds := fs0.fds }
        (sessionFile (partyAddress .B)) = some serClean)
    (hclean_exp : cliExecEval (cliRunEval (concreteHrmModelOps cliProtocolOps cliStoresSpqrOps
        0 0 (fun _ => 0) (fun _ => 0) 0)) (Cmd.init (partyAddress .B) bundleDir) fs0 tape [] = expOut)
    (hrec_ne : serBug ≠ serClean) :
    let cmd := Cmd.init (partyAddress .B) bundleDir
    cliExecPre (cliRunDom bug02Hops) (cliRunEval bug02Hops) cmd fs0.entries tape [] ∧
    cliExecEval (cliRunEval bug02Hops) cmd fs0 tape [] ≠ expOut := by
  intro cmd
  let stClean : StoresState :=
    { identityPeers := [(bytesOfString (partyAddress .B).name, peerIkBs)],
      sessions := [(addressTextBytes (bytesOfString (partyAddress .B).name)
        (BitVec.ofNat 8 (partyAddress .B).device), serClean)] }
  have hpair := validAddressPair_partyAddress
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom bug02Hops) (re := cliRunEval bug02Hops)
    cmd (partyAddress .B) fs0 tape []
    (validCliAddress_of_pair hpair .B) rfl (by rw [ht192]; decide) rfl (by simp [cmd])
    (by
      dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
        LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, cliRunDom, bug02Hops]
      rw [hres, hrd]; exact ⟨hdvr1, hb_all, fun _ hbd => Option.some.inj hbd ▸ hdom_init⟩)
    (by
      intro st' out hok
      dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
        LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, cliRunEval, bug02Hops] at hok
      rw [hres, hrd] at hok; dsimp only at hok; rw [hev_init] at hok
      injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩; exact hcomm.1)
  have hev_clean : cliExecEval (cliRunEval (concreteHrmModelOps cliProtocolOps cliStoresSpqrOps
      0 0 (fun _ => 0) (fun _ => 0) 0)) cmd fs0 tape [] =
      Outcome.exited 0 [] (fsView { fs0 with entries := commitStoresEntries fs0.entries stClean }) := by
    unfold cliExecEval
    rw [show LibsignalBinary.Proofs.Cli.ExtDepsTypes.parseCliAddress
          CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse
          (LibsignalBinary.Proofs.Cli.MainBridge8.cmdAddrBytes cmd) =
        some (bytesOfString (partyAddress .B).name, BitVec.ofNat 8 (partyAddress .B).device) from
          LibsignalBinary.Proofs.Cli.MainBridge2.parseCliAddress_validCliAddress
            (validCliAddress_of_pair hpair .B)]
    have hcond : tape.length ≤ LibsignalBinary.Proofs.Cli.IoDefs.FILE_CAP ∧
        LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd [] = true :=
      ⟨by rw [ht192]; decide, rfl⟩
    have hns : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
        CryptoVerification.SignalSession.maxPlaintextBytes < ([] : List (BitVec 8)).length) := by
      simp [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend]
    simp only [hcond, hns, and_self, ↓reduceIte]
    dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
      LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, cliRunEval, concreteHrmModelOps]
    rw [hres, hrd]; dsimp only; rw [hclean_ev]
  refine ⟨hpre, fun heq => ?_⟩
  rw [hev, ← hclean_exp, hev_clean] at heq
  dsimp only [cmd, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
    LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, cliRunEval, bug02Hops] at heq
  rw [hres, hrd] at heq; dsimp only at heq; rw [hev_init] at heq
  injection heq with _ _ hfs_eq
  exact hrec_ne (Option.some.inj (hcomm.2.symm.trans ((congrFun hfs_eq (sessionFile (partyAddress .B))).trans hclean_fs)))

/-- Main witness theorem for `Bug02`: `cliExecPre` holds for `bug02Hops` on `bug02InitInp`,
and the resulting `cliExecEval` outcome strictly differs from `pqxdhExpectedOutcome` of
`pqInitModel bug02X realPEParams bug02StA0 bug02Bundle bug02Tape` at `sessions/<bob>`. -/
theorem bug02_init_exec_and_ne :
    let fs0 := initFsState (cliProcessInputs bug02InitInp)
    let cmd := Cmd.init (partyAddress .B) bundleDir
    cliExecPre (cliRunDom bug02Hops) (cliRunEval bug02Hops) cmd fs0.entries bug02Tape.toList [] ∧
    cliExecEval (cliRunEval bug02Hops) cmd fs0 bug02Tape.toList [] ≠
      pqxdhExpectedOutcome realPEParams bug02InitInp
        (pqInitModel bug02X realPEParams bug02StA0 bug02Bundle bug02Tape) := by
  intro fs0 cmd
  have hpair := validAddressPair_partyAddress
  have hdomF : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) bug02StA0 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug02_stA0_in_domain
  have hflat_b := bundleFilesFlat_publicBundle bug02Bundle
  obtain ⟨hcap_b, hparse_b⟩ := publicBundleOf_withinCap_and_parse bug02Bundle
  have hfs0 :
      initFsState (cliProcessInputs (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B)
        bug02StA0 cmd
        (CryptoVerification.SignalSession.PublicBundle.files bundleDir (publicBundleOf bug02Bundle))
        bug02Tape.toList [])) = fs0 :=
    congrArg (fun x => initFsState (cliProcessInputs x))
      (pqInitInputsFor_partyAddress realPEParams bug02StA0 bug02Bundle bug02Tape)
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug02StA0)
    (cmd := cmd) (coins := bug02Tape.toList) (stdin := []) hpair (by simp [cmd]) hflat_b
  have hst_ev := storesEval_pqInputsFor hpair hdomF (cmd := cmd) (coins := bug02Tape.toList)
    (stdin := []) (by simp [cmd]) hflat_b
  have hb_all := bundleAllValidRead_pqInitFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug02StA0)
    (peer := partyAddress .B) (coins := bug02Tape.toList) (stdin := []) hpair hflat_b
  have hrd := readBundleData?_eq_some_of_parse_publicBundleFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug02StA0)
    (peer := partyAddress .B) (coins := bug02Tape.toList) (stdin := []) hpair hflat_b
    hcap_b hparse_b (BitVec.ofNat 8 (partyAddress .B).device)
  dsimp only at hdvr hst_ev hb_all hrd; rw [hfs0] at hdvr hst_ev hb_all hrd
  dsimp only [addrOfParty, bug02StA0, Party.other] at hst_ev
  obtain ⟨newSdBug, newSdClean, hdom_init, hev_init, hclean_ev, hrec_ne, hbug_rec_len, hclean_rec_len⟩ :=
    bug02_init_crypto_witness
  have hbd_ik : (bundleDataOfFields bug02Bundle (BitVec.ofNat 8 (partyAddress .B).device)).identityKey =
      ⟨⟨certPk6⟩⟩ := rfl
  rw [hbd_ik] at hev_init hclean_ev; dsimp only at hev_init hclean_ev
  have hcomm := bug02_commit_and_session_fsView (encodeRecordStructure [] (some newSdBug)) hbug_rec_len
  have hclean_comm := bug02_commit_and_session_fsView (encodeRecordStructure [] (some newSdClean)) hclean_rec_len
  dsimp only at hcomm hclean_comm
  exact bug02_init_eval_and_ne_abstract fs0 bug02Tape.toList
    (bundleDataOfFields bug02Bundle (BitVec.ofNat 8 (partyAddress .B).device))
    ({ bytes := certPk6 } : PublicKey).serialize
    (encodeRecordStructure [] (some newSdBug)) (encodeRecordStructure [] (some newSdClean))
    (pqxdhExpectedOutcome realPEParams bug02InitInp
      (pqInitModel bug02X realPEParams bug02StA0 bug02Bundle bug02Tape))
    bug02Tape.toList_length (hdvr.1 [] nofun) hst_ev.1 hb_all hrd
    hdom_init hev_init hclean_ev hcomm hclean_comm.2 bug02_clean_exec_eq_expected hrec_ne

end BugInjection.Proofs.Computational.Tier1b.Bug02Witness
