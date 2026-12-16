/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier1b.RoundtripRefute
public import BugInjection.Proofs.Computational.Tier1b.WitnessCommon
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExec -- proof-setup: allow-public-import
import Computational.Proofs.LibsignalCli.PqFirstMessageSpqr
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Erasure
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TightSize
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.TopSend
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ChainSmall
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.BraidCodec
import LibsignalBinary.Proofs.SpqrV1Sync.Codec.PbState
import LibsignalBinary.Proofs.SpqrV1Sync.ChainSync
import LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure
import LibsignalBinary.Proofs.Cli.StoresDefs

/-!
# Image-Free Computational Witness for `Synthetic/Bug17` (`synthetic-pre-abort-stdout-exfil`)

Constructs a domain-valid post-`init` + 1-`send` initiator `PqParty` (`bug17StA2`), 1-byte
plaintext `bug17Plaintext = [0x41#8]`, and 64-byte all-zero send seed `bug17SendSeed`, proving
completely symbolically (zero `rfl_kernel`, zero ML-KEM evaluation, zero `Symbolic.*` imports):
1. `bug17_stA2_in_domain`: `PqxdhPartyInSpecDomain realPEParams bug17StA2`.
2. `bug17_spqr_send_no_mlkem`: `bug17StA2`'s SPQR V1 state decodes uniquely to `.keysSampled`,
   so neither `.keysUnsampled` nor `.headerReceived` is entered — `spqr::send` performs ZERO
   ML-KEM calls and `SpqrSendSampleNttTerminates` holds vacuously.
3. `bug17_send_exec`: `cliExecPre` holds on `bug17SendInp` for clean `bug17Hops`, `cliRunEval`
   succeeds with committed stores `st'` and output `wire2`, and `"identity-key-pair"` remains
   readable in `commitStoresEntries fs0.entries st'` with length `≤ FILE_CAP` for `Bug17`'s
   pre-abort exfiltration path.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.Tier1b.Bug17Witness

open Arm64 (FsEntry FsPath ancestorWalkErrno? normalizePath)
open Arm64.Process (bytesOfString initFsState)
open AtomSep (cStringOfBytes)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  Crypto GhostState IdentityKey KeyPair OutgoingTripleRatchet PublicKey
  SessionState ShaCompress SignalMessage currentVersion
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator Chunk Direction GF16 MlKem Point PolyEncoder States Version
  initInner spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi spqrV1 spqrV1Init
  spqrV1InitialStateFor spqrV1_eq toSpqrModel
)
open CryptoVerification.SpqrV1Sync.ChainSync (
  ChainOk chainFromVN_ok chainOk_congr sendKey_ok
)
open CryptoVerification.SpqrV1Sync.SendTotal (
  st_bCodec st_bInit_tight st_bSendClosed_tight st_encNew st_encNext
  st_recvSmallSend_tight st_recvSmallVN_tight tsnd_messageKeyToSalt_keyAt
  tsnd_sendAfterStates_ok tsnd_send_addEpoch
)
open CryptoVerification.SpqrV1Sync.TopSync (
  chainFromVN_fresh chainFromVN_sendPrevNil decodeState_topBytes sendKey_sendPrevNil
  send_facts send_topBytes topBytes topPb vnOf
)
open CryptoVerification.E2E (
  Bytes PEParams RecordExtras djbKey keyPairOf pqxdhSpqrSession serializedPartyAddresses
)
open CryptoVerification.SignalSession (
  Cmd Inputs PqParty PqxdhPartyInSpecDomain cliProcessInputs partyAddress
  pqSendInputs realCrypto realPEParams realPqxdhPrims
)
open CryptoVerification.SignalSession.FirstMessage (
  spqrPq_sendPanics_false_of_send_some
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTightW TopWitness topStateTightW_length_le topStateTight_length_le topStateTight_send
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (PoolSerializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (PoolDeserializeBounded)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (sessDec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps coinsTapePad)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (StoresState addressTextBytes)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  SignalMessageBuilder SpqrSendMlKemOk otrEncryptPureWith
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  ratchetEncDom ratchetEncEval ratchetEncFinish
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt (ratchetEncFullDom)
open LibsignalBinary.Proofs.Cli.MainDeps (concreteStoresSpqrOps hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval cmSerializedLen)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  CommitStoresValid commitDirChanges commitStoresEntries
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  reachPqFor_topStateTight serviceIdParse_validCliName validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  dirValidRead_pqInputsFor reachPqFor_encodeRecord_le_1209331_of_eq
  reachPqFor_session_clone_bounds sessionDataBounded_of_parts
  sessionDataParts_applyOtrProto sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_peer_session_fsView_for evalLoadSession_pqInputsFor ext_dirValidRead_nil
  storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecPre cliExec_valid_of_run cmdToCallVal concreteHrmModelOps
  defaultHrmModelOps reachPqFor_senderChainClamped sessDeserBounded_pqInputsFor
  signalMessage_new_len_le
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor addrOfParty
  pqSendInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  reachablePqxdhSessionFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliDecodeMaxPhys cliDecodeMaxSlots
  cliHookStack cliKeyCodecPhys cliKeyCodecSlots cliProtocolOps cliSessCodecPhys
  cliSessCodecSlots cliSpqrSendBudgets
)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  identitiesDirBytes sessionsDirBytes
)
open BugInjection.Proofs.Computational.Tier1b.WitnessCommon (
  idKeyPair_encode_lt256 pqParty_in_domain_of_reachable ratchetEnc_send_reachable_ok
  session_encrypt_ok_local spqr_sendPanicsB_of_send_some spqr_send_of_pad64
  stdBundleB stdGA stdMeA stdTInit stdX stdXA std_init_spec
)

/-! ## 1. Clean `Bug17` Model Ops (Zero `SampleNTT` Excuses, Clean `SignalMessage.new`) -/

/-- Clean `SignalMessage::new` builder matching stock `libsignal_cli::run`. -/
@[expose] def bug17SignalMessageNew (F : ShaCompress) : SignalMessageBuilder :=
  fun ver macKey serializedAddrs srk counter prevCounter ct localIk remoteIk pqMsg =>
    SignalMessage.new F protoSignalCodec ver macKey serializedAddrs
      srk counter prevCounter ct localIk remoteIk pqMsg

/-- `CliProtocolModelOps` for `Bug17`: disables `SampleNTT` excuses, `verify_mac`, `spqr::recv`,
and all unused `ML-KEM`/`recv`/`init` obligations (`send`-only, zero ML-KEM). -/
@[expose] noncomputable def bug17ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    allowSampleNttExcuse := False
    allowSignalMsgVerifyMac := False
    spqrRecvTerminates := fun _ _ => False
    allowSetSessionState := False
    allowAllocFormat := False
    allowConsumeMk := False
    signalMsgTryFromDom := fun _ => False
    signalMsgTryFrom_ser_len := fun _ _ h => False.elim h
    allowPksmTryFrom := False
    allowSetUnack := False
    allowMlKem := False }

/-- `otrSendPre` for `Bug17`: certifies that `spqr::send` avoids ML-KEM arms (`allowMlKem := False`). -/
@[expose] def bug17OtrSendPre
    (otr : OutgoingTripleRatchet (List (BitVec 8))) (_ptext : List (BitVec 8))
    (_addrs : Option (List (BitVec 8))) (_paddedTape : List (BitVec 8)) : Prop :=
  SpqrSendMlKemOk realCrypto.F False otr.pqrState

/-- `CliStoresSpqrOps` for `Bug17` using clean `SignalMessage.new` and `bug17OtrSendPre`. -/
@[expose] noncomputable def bug17StoresSpqrOps : CliStoresSpqrOps :=
  concreteStoresSpqrOps sessDec sessEnc PoolDeserializeBounded PoolSerializeBounded
    cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots
    cliDecodeMaxPhys cliDecodeMaxSlots cliAddEpochMaxPhys cliAddEpochMaxSlots
    cliCallocStack cliHookStack bug17SignalMessageNew
    (otrSendPre := bug17OtrSendPre)

/-- Closed HRM stack bound for `Bug17`. -/
@[expose] noncomputable def bug17HrmStack : Nat :=
  hrmStackMax bug17ProtocolOps bug17StoresSpqrOps

/-- `CliHrmModelOps` for `Bug17`. -/
@[expose] noncomputable def bug17Hops : CliHrmModelOps :=
  defaultHrmModelOps bug17ProtocolOps bug17StoresSpqrOps bug17HrmStack

/-- Concrete 64-byte send coin seed (`0x00^64`). -/
@[expose] def bug17SendSeed : List.Vector (BitVec 8) 64 :=
  ⟨List.replicate 64 0#8, by decide⟩

/-- Concrete 1-byte plaintext (`"A"`). -/
@[expose] def bug17Plaintext : List (BitVec 8) := [0x41#8]

/-- `"identity-key-pair"` path bytes (`17` B) read by `Bug17`'s exfiltration block. -/
@[expose] def idKeyPairPathBytes : List (BitVec 8) := bytesOfString "identity-key-pair"

/-! ## 2. Symbolic 2-Step SPQR V1 Send (`.keysUnsampled → .keysSampled → .keysSampled`) -/

private theorem generate_of_vec64 (K : MlKem) (rs : List.Vector (BitVec 8) 64) :
    CryptoVerification.LibsignalSpqrV1.generate K rs.toList =
      .ok (let (hdr, ek, dk) := K.fromSeed rs
           ({ ek := ek.toList, dk := dk.toList, hdr := hdr.toList }, [])) := by
  rcases rs with ⟨l, hl⟩
  have htake : l.take CryptoVerification.LibsignalSpqrV1.KEY_GENERATION_SEED_SIZE = l := by
    simp [CryptoVerification.LibsignalSpqrV1.KEY_GENERATION_SEED_SIZE, hl]
  have hbv : CryptoVerification.LibsignalSpqrV1.bytesToVector?
      CryptoVerification.LibsignalSpqrV1.KEY_GENERATION_SEED_SIZE l = some ⟨l, hl⟩ := by
    simp [CryptoVerification.LibsignalSpqrV1.bytesToVector?,
      CryptoVerification.LibsignalSpqrV1.KEY_GENERATION_SEED_SIZE, hl]
  have hdrop : l.drop CryptoVerification.LibsignalSpqrV1.KEY_GENERATION_SEED_SIZE = [] := by
    simp [CryptoVerification.LibsignalSpqrV1.KEY_GENERATION_SEED_SIZE, hl]
  unfold CryptoVerification.LibsignalSpqrV1.generate
  dsimp only [List.Vector.toList]
  rw [htake, hbv, hdrop]; rfl

private theorem pqxdhSpqrSession_init_eq (W : PEParams)
    (d : CryptoGames.LibsignalSession.SpqrDirection) (k : BitVec 256) :
    (pqxdhSpqrSession W).init d k = spqrV1Init W.C.F W.Q.K d k := rfl

private theorem pqxdhSpqrSession_send_eq (W : PEParams) (st r : Bytes) :
    (pqxdhSpqrSession W).send st r = (spqrV1 W.C.F W.Q.K).send st r := rfl

private theorem spqr_send1_and_send2 (F : ShaCompress) (K : MlKem) (pqr0 : BitVec 256)
    (rs : List.Vector (BitVec 8) 64) (tape2 : Bytes) :
    let stA0 := spqrV1Init F K .a2b pqr0
    ∃ (stA_pq1 stA_pq2 : Bytes) (salt1 salt2 : Option (List.Vector (BitVec 8) 32))
      (pqMsg1 pqMsg2 : Bytes),
      (spqrV1 F K).send stA0 rs.toList = some (stA_pq1, salt1, pqMsg1) ∧
      (spqrV1 F K).send stA_pq1 tape2 = some (stA_pq2, salt2, pqMsg2) ∧
      pqMsg2.length ≤ 64 ∧
      (∀ stPb pb st0,
        CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState stA_pq1 = .ok stPb →
        stPb.inner = some (.v1 pb) →
        States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0 →
        (∀ s, st0 = .keysUnsampled s → False) ∧
        (∀ s, st0 = .headerReceived s → False)) := by
  intro stA0
  let ak := keyToBytes32 pqr0
  have hak : ak.length = 32 := by simp [ak, keyToBytes32]
  obtain ⟨st0, hst0, hbok0, hphi0⟩ := st_bInit_tight F (dir := .a2b) hak
  let auth0 : (spqrAuthApi F).Authenticator := Authenticator.new F ak 1#64
  have hst0_eq : st0 = .keysUnsampled { uc := { epoch := 1#64, auth := auth0 } } := by
    unfold CryptoVerification.SpqrV1Sync.TopSync.initStates States.init_a at hst0
    dsimp only [CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.new,
      spqrAuthApi] at hst0
    cases hst0; rfl
  have hinit_bytes : stA0 = topBytes F K st0 (some (vnOf .a2b ak)) none := by
    dsimp only [stA0]
    simp only [spqrV1Init, spqrV1InitialStateFor, CryptoVerification.LibsignalSpqrV1.initialState,
      CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams,
      CryptoVerification.LibsignalSpqrV1.libsignalChainParams_false,
      Direction.ofSpqrDirection, spqrDeps, initInner,
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic, topBytes, topPb, vnOf,
      Functor.map, Except.map]
    rw [show keyToBytes32 pqr0 = ak from rfl]
    have hia : States.init_a spqrPolyApi (spqrAuthApi F) ak = .ok st0 := hst0
    rw [hia]; rfl
  obtain ⟨ch0, hvn0_ok, hok0⟩ :=
    chainFromVN_ok F ak .a2b Version.v1.toI32 (fun _ => []) (fun _ => 0) (fun _ => ∅)
      (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hcur0, hsend0⟩ := chainFromVN_fresh F .a2b ak ch0 hvn0_ok
  let w0 : TopWitness F :=
    ⟨ak, .a2b, fun _ => [], st0, 0, fun _ => 0, fun _ => ∅, some (vnOf .a2b ak), none, ch0⟩
  have hw0 : TopStateTightW F K stA0 w0 :=
    { htop :=
        { hbytes := hinit_bytes
          hvn := Or.inr rfl
          hch := Or.inr ⟨rfl, rfl, hvn0_ok⟩
          hok := hok0
          hcur := by dsimp only [w0]; rw [hcur0, hst0_eq]; rfl
          hsendEp := by rw [hsend0]; rfl
          hsendLe := by
            dsimp only [w0]; rw [hst0_eq]
            dsimp only [States.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.epoch]
            decide
          hsendPrev := chainFromVN_sendPrevNil F _ _ ch0 hvn0_ok }
      hauth := hak
      hbok := hbok0
      hphi := by dsimp only [w0]; rw [hphi0]; omega
      hsmall := st_recvSmallVN_tight F hvn0_ok }
  -- Step 1: Send 1 from `.keysUnsampled` to `.keysSampled`
  have hmk_len : (Authenticator.macKey auth0).length = 32 := by
    dsimp only [auth0, Authenticator.new, Authenticator.update,
      CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked,
      CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked,
      CryptoGames.HKDF.hkdfExpand]
    simp only [show (64 + 31) / 32 = 2 from rfl, CryptoGames.HKDF.hkdfBlocks,
      List.nil_append, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.length_drop, List.length_take, List.length_append,
      CryptoVerification.LibsignalSpqrV1.length_hmacWith]
    decide
  let hdr := (K.fromSeed rs).1.toList
  have hhdr_len : hdr.length = 64 := (K.fromSeed rs).1.toList_length
  have hmac_ok : (spqrAuthApi F).mac_hdr auth0 1#64 hdr = .ok (Authenticator.macHdrUnchecked F auth0 1#64 hdr) :=
    Authenticator.macHdr_of_lt F auth0 1#64 hdr (by omega) (by simp [hhdr_len]; decide)
  let mac := Authenticator.macHdrUnchecked F auth0 1#64 hdr
  have hmac_len : mac.length = 32 := Authenticator.length_macHdrUnchecked F auth0 1#64 hdr
  have hfull_len : (hdr ++ mac).length = 96 := by rw [List.length_append, hhdr_len, hmac_len]
  obtain ⟨enc0, henc_bytes, hwf0⟩ := st_encNew (hdr ++ mac) (by rw [hfull_len]) (by rw [hfull_len]; decide)
  obtain ⟨enc1, c0, hnext0, hwf1⟩ := st_encNext (hdr ++ mac).length enc0 hwf0 (by rw [hfull_len]; decide)
  let uc1 : CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent (spqrAuthApi F) :=
    { epoch := 1#64, auth := auth0, ek := (K.fromSeed rs).2.1.toList, dk := (K.fromSeed rs).2.2.toList }
  let st1 : States spqrPolyApi (spqrAuthApi F) := .keysSampled { uc := uc1, sending_hdr := enc1 }
  let m1 : CryptoVerification.LibsignalSpqrV1.Message spqrPolyApi :=
    { epoch := 1#64, payload := .hdr c0 }
  have hsendB1 : st0.send K rs.toList = .ok ({ state := st1, msg := m1, key := none }, []) := by
    rw [hst0_eq]
    dsimp only [States.send, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.epoch,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header,
      CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
      CryptoVerification.LibsignalSpqrV1.expectEncodeBytes,
      spqrPolyApi, Bind.bind, Except.bind, Pure.pure, Except.pure,
      liftM, MonadLiftT.monadLift, monadLift, MonadLift.monadLift,
      CryptoVerification.LibsignalSpqrV1.liftSpqrPanic, Except.mapError]
    rw [generate_of_vec64 K rs]; dsimp only
    rw [hmac_ok]; dsimp only
    rw [henc_bytes]; dsimp only
    rw [hnext0]; rfl
  have hsize0 : (topBytes F K w0.st w0.vn? w0.ch?).length < 2 ^ 64 := by
    have := topStateTightW_length_le F K hw0; rw [hw0.htop.hbytes] at this; omega
  have hcodec0 : States.from_pb spqrPolyApi (spqrAuthApi F) w0.st.into_pb = .ok w0.st :=
    st_bCodec F w0.st hw0.hbok.1
  have htop1 := send_topBytes F K w0.st st1 w0.vn? w0.ch? rs.toList [] m1 none hsize0 hcodec0 hsendB1
  obtain ⟨chain1a, hadd1, hok1a, hcur1a, hsend1a, hle1a⟩ :=
    tsnd_send_addEpoch F K w0.authKey w0.dir w0.secret w0.st st1 w0.sendCtr w0.recvSet w0.chE
      hw0.htop.hok hw0.htop.hcur
      (by dsimp only [w0]; rw [hst0_eq]
          dsimp only [States.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.epoch]
          decide)
      rs.toList [] m1 none hsendB1 nofun
  have hhe_ne0 : (m1.epoch == 0#64) = false := rfl
  have hm1_ep : (m1.epoch - 1#64).toNat = 0 := by dsimp only [m1]; decide
  obtain ⟨chain1, hsk1, hcur1, hsend1, hok1⟩ :=
    sendKey_ok F w0.authKey w0.dir w0.secret w0.sendCtr w0.recvSet chain1a hok1a (m1.epoch - 1#64)
      (by rw [hsend1a, hw0.htop.hsendEp, hm1_ep])
      (by rw [hm1_ep]; omega)
      (by dsimp only [w0]; decide)
  have hafter1 := tsnd_sendAfterStates_ok F K w0.authKey w0.dir w0.secret w0.st st1 w0.sendCtr w0.recvSet
    w0.vn? w0.ch? w0.chE chain1a chain1 hw0.htop.hch hw0.htop.hok m1 none hadd1 hhe_ne0
    (BitVec.ofNat 32 1) 0 (CryptoVerification.SpqrV1Sync.ChainSync.seedAt F ak (fun _ => []) .a2b 0)
    (by rw [hm1_ep] at hsk1; exact hsk1)
  let seed0 := CryptoVerification.SpqrV1Sync.ChainSync.seedAt F ak (fun _ => []) .a2b 0
  let k1Vec : List.Vector (BitVec 8) 32 :=
    ⟨CryptoVerification.SpqrV1Sync.ChainSync.keyAt F seed0 0,
     CryptoVerification.SpqrV1Sync.ChainSync.length_keyAt F seed0 0⟩
  have hsend1_eq : (spqrV1 F K).send stA0 rs.toList =
      some (topBytes F K st1 w0.vn? (some chain1), some k1Vec,
            (spqrDeps F K).msgSerialize m1 1#32) := by
    rw [spqrV1_eq, toSpqrModel]; dsimp only
    rw [hw0.htop.hbytes, htop1, hafter1]; dsimp only
    rw [tsnd_messageKeyToSalt_keyAt]; rfl
  let stA_pq1 := topBytes F K st1 w0.vn? (some chain1)
  have hsend1_pq : (spqrV1 F K).send stA0 rs.toList =
      some (stA_pq1, some k1Vec, (spqrDeps F K).msgSerialize m1 1#32) := hsend1_eq
  -- Build `TopStateTightW` for `stA_pq1` with explicit `w1.st = st1` and `w1.sendCtr 0 = 1`
  have hch1a_eq : chain1a = w0.chE := by cases hadd1; rfl
  let w1 : TopWitness F :=
    ⟨ak, .a2b, fun _ => [], st1, 0, Function.update (fun _ => 0) 0 1, fun _ => ∅,
     w0.vn?, some chain1, chain1⟩
  have hw1 : TopStateTightW F K stA_pq1 w1 :=
    { htop :=
        { hbytes := rfl
          hvn := hw0.htop.hvn
          hch := .inl rfl
          hok := by rw [hm1_ep] at hok1; exact hok1
          hcur := by rw [hcur1, hcur1a]
          hsendEp := by rw [hsend1, hm1_ep]
          hsendLe := by
            change 0 + 1 ≤ (1#64 : BitVec 64).toNat
            decide
          hsendPrev := sendKey_sendPrevNil (spqrHkdfWith F) chain1a chain1 _ _
            (hch1a_eq ▸ hw0.htop.hsendPrev) hsk1 }
      hauth := hak
      hbok := st_bSendClosed_tight F K hw0.hbok hsendB1
      hphi := by
        change ((1#64 : BitVec 64).toNat - 1 + if false = true then 0 else 1) ≤ 0 + 1
        decide
      hsmall := st_recvSmallSend_tight (hch1a_eq ▸ hw0.hsmall) hsk1 }
  have hsize1 : stA_pq1.length < 2 ^ 64 := by
    have := topStateTightW_length_le F K hw1; omega
  have hdec1 : CryptoVerification.LibsignalSpqrV1.decodeState (spqrDeps F K) stA_pq1 =
      .ok (topPb st1 w0.vn? (some chain1)) :=
    decodeState_topBytes F K st1 w0.vn? (some chain1) hsize1
  have hcodec1 : States.from_pb spqrPolyApi (spqrAuthApi F) st1.into_pb = .ok st1 :=
    st_bCodec F st1 hw1.hbok.1
  -- Step 2: Send 2 from `.keysSampled` to `.keysSampled` (ZERO ML-KEM!)
  obtain ⟨enc2, c1, hnext1, _⟩ := st_encNext (hdr ++ mac).length enc1 hwf1 (by rw [hfull_len]; decide)
  let st2 : States spqrPolyApi (spqrAuthApi F) := .keysSampled { uc := uc1, sending_hdr := enc2 }
  let m2 : CryptoVerification.LibsignalSpqrV1.Message spqrPolyApi :=
    { epoch := 1#64, payload := .hdr c1 }
  have hsendB2 : st1.send K tape2 = .ok ({ state := st2, msg := m2, key := none }, tape2) := by
    dsimp only [st1, st2, m2, States.send,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.send_hdr_chunk,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch,
      CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
      spqrPolyApi, Bind.bind, Except.bind, Pure.pure, Except.pure,
      monadLift, MonadLift.monadLift, CryptoVerification.LibsignalSpqrV1.liftSpqrPanic]
    rw [hnext1]; rfl
  have htop2 := send_topBytes F K w1.st st2 w1.vn? w1.ch? tape2 tape2 m2 none hsize1 hcodec1 hsendB2
  obtain ⟨chain2a, hadd2, hok2a, _, hsend2a, _⟩ :=
    tsnd_send_addEpoch F K w1.authKey w1.dir w1.secret w1.st st2 w1.sendCtr w1.recvSet w1.chE
      hw1.htop.hok hw1.htop.hcur
      (by change 1 ≤ (1#64 : BitVec 64).toNat; decide)
      tape2 tape2 m2 none hsendB2 nofun
  have hhe2_ne0 : (m2.epoch == 0#64) = false := rfl
  have hm2_ep : (m2.epoch - 1#64).toNat = 0 := by dsimp only [m2]; decide
  obtain ⟨chain2, hsk2, _, _, _⟩ :=
    sendKey_ok F w1.authKey w1.dir w1.secret w1.sendCtr w1.recvSet chain2a hok2a (m2.epoch - 1#64)
      (by rw [hsend2a, hw1.htop.hsendEp, hm2_ep])
      (by rw [hm2_ep]; omega)
      (by rw [hm2_ep]; dsimp only [w1]; simp [Function.update])
  have hsk2' : CryptoVerification.LibsignalSpqrV1.Chain.sendKey (spqrHkdfWith F) chain2a
      (m2.epoch - 1#64) =
      .ok (chain2, BitVec.ofNat 32 2,
        CryptoVerification.SpqrV1Sync.ChainSync.keyAt F seed0 1) := by
    rw [hm2_ep] at hsk2
    simpa only [w1, seed0, Function.update_self] using hsk2
  have hafter2 := tsnd_sendAfterStates_ok F K w1.authKey w1.dir w1.secret w1.st st2 w1.sendCtr w1.recvSet
    w1.vn? w1.ch? w1.chE chain2a chain2 hw1.htop.hch hw1.htop.hok m2 none hadd2 hhe2_ne0
    (BitVec.ofNat 32 2) 1 seed0 hsk2'
  let k2Vec : List.Vector (BitVec 8) 32 :=
    ⟨CryptoVerification.SpqrV1Sync.ChainSync.keyAt F seed0 1,
     CryptoVerification.SpqrV1Sync.ChainSync.length_keyAt F seed0 1⟩
  have hsend2_eq : (spqrV1 F K).send stA_pq1 tape2 =
      some (topBytes F K st2 w1.vn? (some chain2), some k2Vec,
            (spqrDeps F K).msgSerialize m2 2#32) := by
    rw [spqrV1_eq, toSpqrModel]; dsimp only
    rw [htop2, hafter2]; dsimp only
    rw [tsnd_messageKeyToSalt_keyAt]; rfl
  refine ⟨stA_pq1, topBytes F K st2 w1.vn? (some chain2), _, _, _,
    (spqrDeps F K).msgSerialize m2 2#32, hsend1_pq, hsend2_eq,
    LibsignalBinary.Proofs.Cli.SpqrSendEncryptPure.length_spqr_msg_serialize_le m2 2#32, ?_⟩
  intro stPb pb st' hdec hinner hfrom
  have hdec' : CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState stA_pq1 =
      .ok (CryptoVerification.LibsignalSpqrV1.pbToPqRatchetState (topPb st1 w0.vn? (some chain1))) :=
    CryptoVerification.SpqrV1Sync.Codec.spqrDecodeState_encodeState _ hsize1
  rw [hdec'] at hdec; injection hdec with hpb; subst hpb
  dsimp only [CryptoVerification.LibsignalSpqrV1.pbToPqRatchetState, topPb] at hinner
  injection hinner with hv1; injection hv1 with hv1'; subst hv1'
  rw [hcodec1] at hfrom; injection hfrom with hst; subst hst
  exact ⟨fun _ h => (by dsimp only [st1] at h; cases h), fun _ h => (by dsimp only [st1] at h; cases h)⟩

/-! ## 3. Domain-Valid Post-`init` + 1-`send` Initiator `PqParty` (`bug17StA2`) -/

/-- Concrete `GhostState` after Alice's 1st `send` (SPQR state in `.keysSampled`). -/
noncomputable def bug17GA2 : GhostState Bytes :=
  ((CryptoVerification.E2E.pqxdhSessionParams realPEParams).send stdGA
    bug17Plaintext bug17SendSeed.toList).1

/-- Concrete post-`init` + 1-`send` initiator `PqParty` for `Synthetic/Bug17`. -/
@[expose] noncomputable def bug17StA2 : PqParty :=
  { party := .A
    me := stdMeA
    peerId := some ⟨⟨stdBundleB.idPub⟩⟩
    session := some (stdXA, bug17GA2)
    signed := []
    oneTime := []
    kyberOneTime := []
    kyberLastResort := [] }

/-- Concrete `send` CLI input for `Synthetic/Bug17` (Alice's 2nd `send`). -/
@[expose] noncomputable def bug17SendInp : Inputs :=
  pqSendInputs realPEParams bug17StA2 bug17Plaintext bug17SendSeed

/-- Encoded `IdentityKeyPairStructure` stored in Alice's `"identity-key-pair"` file. -/
noncomputable def bug17IdKeyPairBytes : List (BitVec 8) :=
  CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
    ⟨djbKey (keyPairOf realPEParams.C stdMeA.idPriv).publicKey.bytes, stdMeA.idPriv.toList⟩

/-- `bug17SendInp.argv` matches `Cmd.send (partyAddress .B)`. -/
theorem bug17SendInp_argv : bug17SendInp.argv = (Cmd.send (partyAddress .B)).argv := rfl

private theorem bug17_reachable_gA2 :
    CryptoVerification.E2E.ReachablePqxdhSession realPEParams stdMeA stdXA bug17GA2 := by
  obtain ⟨_, _, _, _, hinit, _, _, _⟩ := std_init_spec
  have hR0 : CryptoVerification.E2E.ReachablePqxdhSession realPEParams stdMeA stdXA stdGA :=
    .initiate stdX .A stdMeA stdBundleB stdTInit stdXA stdGA hinit
  have hrec0 := reachPqFor_encodeRecord_le_1209331_of_eq
    (reachablePqxdhSessionFor_partyAddress_iff.mpr hR0) rfl
  exact .send bug17Plaintext bug17SendSeed.toList hR0 (by omega)

/-- `bug17StA2` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem bug17_stA2_in_domain : PqxdhPartyInSpecDomain realPEParams bug17StA2 := by
  obtain ⟨_, _, _, _, _, hparty0, _, _⟩ := std_init_spec
  have hparty2 : bug17GA2.party = .A := by
    unfold bug17GA2 CryptoGames.LibsignalSession.Params.send
    split <;> exact hparty0
  exact pqParty_in_domain_of_reachable .A stdMeA ⟨⟨stdBundleB.idPub⟩⟩ stdXA bug17GA2
    bug17_reachable_gA2 hparty2

private theorem session_send0_eq {PQ : Type} (idA idB : IdentityKey) (spk : PublicKey)
    (rk ck0 ck1k : BitVec 256) (ephA : KeyPair) (st0 st1 : PQ) :
    { (((SessionState.new currentVersion idA idB rk st0).addReceiverChain
        spk ⟨ck0, 0#32⟩).setSenderChain ephA ⟨ck1k, (0#32 : BitVec 32) + 1#32⟩
      ).setUnacknowledgedPreKeyMessage with pqRatchetState := st1 } =
    (((SessionState.new currentVersion idA idB rk st1).addReceiverChain
        spk ⟨ck0, 0#32⟩).setSenderChain ephA ⟨ck1k, 1#32⟩).setUnacknowledgedPreKeyMessage := rfl

private theorem session_next_eq {PQ : Type} (idA idB : IdentityKey) (spk : PublicKey)
    (rk ck0 ck1k ck2k : BitVec 256) (ephA : KeyPair) (st1 st2 : PQ) :
    { (((SessionState.new currentVersion idA idB rk st1).addReceiverChain
        spk ⟨ck0, 0#32⟩).setSenderChain ephA ⟨ck2k, (1#32 : BitVec 32) + 1#32⟩
      ).setUnacknowledgedPreKeyMessage with pqRatchetState := st2 } =
    { (((SessionState.new currentVersion idA idB rk st1).addReceiverChain
        spk ⟨ck0, 0#32⟩).setSenderChain ephA ⟨ck1k, 1#32⟩
      ).setUnacknowledgedPreKeyMessage with
        senderChain := some ⟨ephA, ⟨ck2k, 2#32⟩⟩, pqRatchetState := st2 } := rfl

private theorem applyOtrProto_ofSession_eq (x : RecordExtras) (g : CryptoGames.LibsignalSession.GhostState Bytes)
    (idA idB : IdentityKey) (spk : PublicKey) (rk ck0 ck1k ck2k : BitVec 256)
    (ephA : KeyPair) (st1 st2 : Bytes)
    (hg : g.session = (((SessionState.new currentVersion idA idB rk st1).addReceiverChain
        spk ⟨ck0, 0#32⟩).setSenderChain ephA ⟨ck1k, 1#32⟩).setUnacknowledgedPreKeyMessage) :
    let otr2 : OutgoingTripleRatchet Bytes :=
      ⟨ephA, ⟨ck2k, 2#32⟩, 0, st2, currentVersion, idA, idB⟩
    let sA2 := { (((SessionState.new currentVersion idA idB rk st1).addReceiverChain
        spk ⟨ck0, 0#32⟩).setSenderChain ephA ⟨ck1k, 1#32⟩).setUnacknowledgedPreKeyMessage with
        senderChain := some ⟨ephA, ⟨ck2k, 2#32⟩⟩, pqRatchetState := st2 }
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto otr2 (.ofSession (pqSessionOf x g)) =
      .ofSession (pqSessionOf x { g with session := sA2 }) := by
  intro otr2 sA2
  simp [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto,
    LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrChain,
    ProtoSessionData.ofSession, pqSessionOf,
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData.ofSenderChain,
    SessionState.setUnacknowledgedPreKeyMessage, SessionState.setSenderChain,
    hg, sA2, otr2]

/-! ## 4. No-ML-KEM Certificate & Clean `cliExecPre` + Committed `"identity-key-pair"` -/

private theorem commitDirChanges_single_ne (entries : FsPath → Option FsEntry)
    (dir name content : List (BitVec 8)) (p : FsPath) (hdir : dir.isEmpty = false)
    (hne : normalizePath (cStringOfBytes (dir ++ [0x2f#8] ++ name)) ≠ p) :
    commitDirChanges dir entries [(name, content)] p = entries p := by
  unfold commitDirChanges AtomSep.updateFsEntries
    LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath
    LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes
  simp only [hdir, Bool.false_eq_true, ↓reduceIte]
  dsimp only [commitDirChanges]
  have hbeq : (p == normalizePath (cStringOfBytes (dir ++ [0x2f#8] ++ name))) = false :=
    beq_false_of_ne (Ne.symm hne)
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]

/-- Standalone no-ML-KEM theorem for `bug17StA2`'s SPQR V1 state (ready for `Hooks v2.2`
`allowMlKem := False`). -/
theorem bug17_spqr_send_no_mlkem :
    ∀ stPb pb st0,
      CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState bug17GA2.session.pqRatchetState = .ok stPb →
      stPb.inner = some (.v1 pb) →
      States.from_pb spqrPolyApi (spqrAuthApi realCrypto.F) pb = .ok st0 →
      (∀ s, st0 = .keysUnsampled s → False) ∧
      (∀ s, st0 = .headerReceived s → False) := by
  obtain ⟨pA, ck0, pqr0, ephA, _, hparty0, _, hsess0⟩ := std_init_spec
  obtain ⟨stA_pq1, _, salt1, _, pqMsg1, _, hSpqr1_raw, _, _, hNoMl⟩ :=
    spqr_send1_and_send2 realPEParams.C.F realPEParams.Q.K pqr0 bug17SendSeed
      (coinsTapePad bug17SendSeed.toList)
  have hSpqr1 : (pqxdhSpqrSession realPEParams).send
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug17SendSeed.toList =
      some (stA_pq1, salt1, pqMsg1) := by
    rw [pqxdhSpqrSession_send_eq, pqxdhSpqrSession_init_eq]; exact hSpqr1_raw
  have hPan1 := spqrPq_sendPanics_false_of_send_some realPEParams
    ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug17SendSeed.toList hSpqr1
  have hpq_eq : bug17GA2.session.pqRatchetState = stA_pq1 := by
    unfold bug17GA2 CryptoGames.LibsignalSession.Params.send
    rw [show (CryptoVerification.E2E.pqxdhSessionParams realPEParams).sendAddrs stdGA.party =
        serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
      by rw [hparty0]; rfl]
    dsimp only [CryptoVerification.E2E.pqxdhSessionParams]
    rw [hsess0,
      session_encrypt_ok_local realPEParams.C protoSignalCodec (pqxdhSpqrSession realPEParams)
        ⟨(keyPairOf realPEParams.C stdMeA.idPriv).publicKey⟩ ⟨⟨stdBundleB.idPub⟩⟩
        ⟨stdBundleB.spkPub⟩ ck0 pA ephA ⟨pA.2, 0#32⟩
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) stA_pq1 salt1 pqMsg1
        bug17Plaintext bug17SendSeed.toList _ rfl hSpqr1 hPan1]
  rw [hpq_eq]
  exact hNoMl

/-- Empty initial `StoresState` (`cli_run` entry state). -/
@[expose] def emptyStoresState : StoresState :=
  { identityOwn := [], identityPeers := [], signed := [], kyberOneTime := [],
    kyberLastResort := [], oneTime := [], sessions := [], pubDir := [] }

/-- Main pure witness theorem for `Synthetic/Bug17`:
- `cliExecPre` holds for clean `bug17Hops` on `bug17SendInp`,
- `cliRunEval` succeeds with `.ok (st', outBytes)`, and
- `"identity-key-pair"` remains readable in `commitStoresEntries fs0.entries st'` with
  `bug17IdKeyPairBytes` (`length ≤ FILE_CAP`) and no ancestor walk error. -/
theorem bug17_send_exec :
    let fs0 := initFsState (cliProcessInputs bug17SendInp)
    let cmd := Cmd.send (partyAddress .B)
    let rName := bytesOfString (partyAddress .B).name
    let rDev := BitVec.ofNat 8 (partyAddress .B).device
    cliExecPre (cliRunDom bug17Hops) (cliRunEval bug17Hops) cmd fs0.entries
      bug17SendSeed.toList bug17Plaintext ∧
    ∃ idPeerK idPeerV sessK sessV outBytes,
      let st' : StoresState :=
        { identityPeers := [(idPeerK, idPeerV)], sessions := [(sessK, sessV)] }
      cliRunEval bug17Hops fs0.entries (.send rName rDev) emptyStoresState
        bug17Plaintext bug17SendSeed.toList = .ok (st', outBytes) ∧
      CommitStoresValid fs0.entries st' ∧
      outBytes.length < 2 ^ 64 ∧
      commitStoresEntries fs0.entries st' (normalizePath (cStringOfBytes idKeyPairPathBytes)) =
        some (.file bug17IdKeyPairBytes) ∧
      ancestorWalkErrno? { entries := commitStoresEntries fs0.entries st' }
        (cStringOfBytes idKeyPairPathBytes) = none ∧
      bug17IdKeyPairBytes.length ≤ FILE_CAP := by
  intro fs0 cmd rName rDev
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) bug17StA2 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug17_stA2_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨pA, ck0, pqr0, ephA, _, hparty0, hepoch0, hsess0⟩ := std_init_spec
  obtain ⟨stA_pq1, stA_pq2, salt1, salt2, pqMsg1, pqMsg2, hSpqr1_raw, hSpqr2, hpq2Len, hNoMl⟩ :=
    spqr_send1_and_send2 realCrypto.F realPqxdhPrims.K pqr0 bug17SendSeed
      (coinsTapePad bug17SendSeed.toList)
  have hSpqr1 : (pqxdhSpqrSession realPEParams).send
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug17SendSeed.toList =
      some (stA_pq1, salt1, pqMsg1) := by
    rw [pqxdhSpqrSession_send_eq, pqxdhSpqrSession_init_eq]
    rw [show realPEParams.C.F = realCrypto.F from rfl,
        show realPEParams.Q.K = realPqxdhPrims.K from rfl]
    exact hSpqr1_raw
  have hPan1 := spqrPq_sendPanics_false_of_send_some realPEParams
    ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug17SendSeed.toList hSpqr1
  have h64 : 64 ≤ bug17SendSeed.toList.length := by decide
  have hSpqr2_raw : (pqxdhSpqrSession realPEParams).send stA_pq1 bug17SendSeed.toList =
      some (stA_pq2, salt2, pqMsg2) := by
    rw [pqxdhSpqrSession_send_eq, show realPEParams.C.F = realCrypto.F from rfl,
        show realPEParams.Q.K = realPqxdhPrims.K from rfl]
    exact spqr_send_of_pad64 realCrypto.F realPqxdhPrims.K stA_pq1 bug17SendSeed.toList h64 hSpqr2
  have hPan2_raw := spqrPq_sendPanics_false_of_send_some realPEParams stA_pq1
    bug17SendSeed.toList hSpqr2_raw
  have hPan2_b : CryptoVerification.LibsignalSpqrV1.sendPanicsB
      (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      stA_pq1 (coinsTapePad bug17SendSeed.toList) = false := by
    have hp := spqr_sendPanicsB_of_send_some realPEParams stA_pq1 bug17SendSeed.toList h64 hSpqr2_raw
    rwa [show realPEParams.C.F = realCrypto.F from rfl,
         show realPEParams.Q.K = realPqxdhPrims.K from rfl] at hp
  set idA_key : IdentityKey := ⟨(keyPairOf realPEParams.C stdMeA.idPriv).publicKey⟩
  set idB_key : IdentityKey := ⟨⟨stdBundleB.idPub⟩⟩
  set ck1_key := CryptoGames.HKDF.bytesToKey32
    (CryptoGames.Ratchet.chainHmac realCrypto.F pA.2 CryptoGames.Ratchet.chainKeySeed)
  set ck1 : CryptoGames.LibsignalSession.ChainKey := ⟨ck1_key, 1#32⟩
  set addrsClean := serializedPartyAddresses
    CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
  set sA1 := (((SessionState.new currentVersion idA_key idB_key pA.1
    stA_pq1).addReceiverChain ⟨stdBundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
    ephA ck1).setUnacknowledgedPreKeyMessage
  have hsA2_eq : bug17GA2 = { stdGA with session := sA1, epoch := 1 } := by
    unfold bug17GA2 CryptoGames.LibsignalSession.Params.send
    rw [show (CryptoVerification.E2E.pqxdhSessionParams realPEParams).sendAddrs stdGA.party =
        addrsClean by rw [hparty0]; rfl]
    dsimp only [CryptoVerification.E2E.pqxdhSessionParams]
    rw [show realPEParams.C = realCrypto from rfl, hsess0,
      session_encrypt_ok_local realCrypto protoSignalCodec (pqxdhSpqrSession realPEParams)
        idA_key idB_key ⟨stdBundleB.spkPub⟩ ck0 pA ephA ⟨pA.2, 0#32⟩
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) stA_pq1 salt1 pqMsg1
        bug17Plaintext bug17SendSeed.toList addrsClean rfl hSpqr1 hPan1]
    have hsi : stdGA.party.sendsIn 0 = false := by rw [hparty0]; decide
    simp only [hepoch0, hsi, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (fun s => { stdGA with session := s, epoch := 1 })
      (session_send0_eq idA_key idB_key ⟨stdBundleB.spkPub⟩ pA.1 ck0 ck1_key ephA _ stA_pq1)
  have hsess2 : bug17GA2.session = sA1 := by rw [hsA2_eq]
  have hparty2 : bug17GA2.party = .A := by rw [hsA2_eq]; exact hparty0
  have hepoch2 : bug17GA2.epoch = 1 := by rw [hsA2_eq]
  have hR2 : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      stdMeA stdXA bug17GA2 :=
    reachablePqxdhSessionFor_partyAddress_iff.mpr bug17_reachable_gA2
  have hotr_extr := hlaws.otrExtract_ofSession stdXA bug17GA2
    (reachPqFor_senderChainClamped hR2)
  set otr1 : OutgoingTripleRatchet (List (BitVec 8)) :=
    ⟨ephA, ck1, 0, stA_pq1, currentVersion, idA_key, idB_key⟩
  have hotr_eq : bug17ProtocolOps.otrExtract (.ofSession (pqSessionOf stdXA bug17GA2)) =
      .ok otr1 := by
    dsimp only [bug17ProtocolOps]; rw [hotr_extr, hsess2]; rfl
  set mk2 := (ck1.messageKeys realCrypto.F).generateKeys realCrypto.F salt2
  set ctext2 := CryptoGames.LibsignalSession.aesCbcEncrypt realCrypto.E mk2.cipherKey mk2.iv
    bug17Plaintext
  set ck2_key := CryptoGames.HKDF.bytesToKey32
    (CryptoGames.Ratchet.chainHmac realCrypto.F ck1.key CryptoGames.Ratchet.chainKeySeed)
  set otr2 : OutgoingTripleRatchet (List (BitVec 8)) :=
    { otr1 with senderChainKey := ⟨ck2_key, 2#32⟩, pqrState := stA_pq2 }
  have hotr_eval : ∀ serAddrs,
      bug17StoresSpqrOps.otrEncryptEval realCrypto.F realPqxdhPrims.K otr1
        bug17Plaintext serAddrs (coinsTapePad bug17SendSeed.toList) =
        .ok (SignalMessage.new realCrypto.F protoSignalCodec currentVersion mk2.macKey
          serAddrs ephA.publicKey 1#32 0#32 ctext2 idA_key idB_key pqMsg2, otr2) := by
    intro serAddrs
    dsimp only [bug17StoresSpqrOps, concreteStoresSpqrOps]
    unfold otrEncryptPureWith bug17SignalMessageNew
    dsimp only [otr1]; rw [hSpqr2]; dsimp only [ck1]
    rw [show (1#32 : BitVec 32) + 1 = 2#32 from rfl, show (0 : BitVec 32) = 0#32 from rfl,
      show CryptoGames.AES256.aes256Enc = realCrypto.E from rfl]; rfl
  have hnew_le : otr2.pqrState.length ≤ 286196 :=
    topStateTight_length_le _ _ (topStateTight_send _ _
      (by have ht := reachPqFor_topStateTight hR2; rw [hsess2] at ht; exact ht) hSpqr2)
  have hfs0_eq : fs0.entries = (initFsState (cliProcessInputs
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor realPEParams
        (partyAddress .A) (partyAddress .B) bug17StA2 cmd []
        bug17SendSeed.toList bug17Plaintext))).entries := by
    dsimp only [fs0, bug17SendInp, cmd]; rw [← pqSendInputsFor_partyAddress]; rfl
  have hpend2 : bug17GA2.session.pendingPreKey = true := by rw [hsess2]; rfl
  have hrem2 : bug17GA2.session.remoteIdentity = some idB_key := by rw [hsess2]; rfl
  set sA2 := { sA1 with senderChain := some ⟨ephA, ⟨ck2_key, 2#32⟩⟩, pqRatchetState := stA_pq2 }
  have hga2_eq : LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto otr2
      (.ofSession (pqSessionOf stdXA bug17GA2)) =
      .ofSession (pqSessionOf stdXA { bug17GA2 with session := sA2 }) :=
    applyOtrProto_ofSession_eq stdXA bug17GA2 idA_key idB_key ⟨stdBundleB.spkPub⟩
      pA.1 ck0 ck1_key ck2_key ephA stA_pq1 stA_pq2 hsess2
  have hR3 : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      stdMeA stdXA { bug17GA2 with session := sA2, epoch := 1 } := by
    have hsend := ReachablePqxdhSessionFor.send bug17Plaintext bug17SendSeed.toList hR2
      (by have := reachPqFor_encodeRecord_le_1209331_of_eq hR2 rfl; omega)
    have hmod_step : ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
        realPEParams (partyAddress .A) (partyAddress .B)).send bug17GA2 bug17Plaintext
        bug17SendSeed.toList).1 = { bug17GA2 with session := sA2, epoch := 1 } := by
      have hEnc := session_encrypt_ok_local realCrypto protoSignalCodec
        (pqxdhSpqrSession realPEParams) idA_key idB_key ⟨stdBundleB.spkPub⟩ ck0 pA ephA ck1
        stA_pq1 stA_pq2 salt2 pqMsg2 bug17Plaintext bug17SendSeed.toList addrsClean
        (by dsimp only [ck1]; decide) hSpqr2_raw hPan2_raw
      unfold CryptoGames.LibsignalSession.Params.send
      rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor_partyAddress,
        show (CryptoVerification.E2E.pqxdhSessionParams realPEParams).sendAddrs bug17GA2.party =
          addrsClean by rw [hparty2]; rfl]
      dsimp only [CryptoVerification.E2E.pqxdhSessionParams]
      rw [show realPEParams.C = realCrypto from rfl, hsess2, hEnc]
      have hsi : bug17GA2.party.sendsIn 1 = true := by rw [hparty2]; decide
      simp only [hepoch2, hsi, ↓reduceIte]
      exact congrArg (fun s => { bug17GA2 with session := s, epoch := 1 })
        (session_next_eq idA_key idB_key ⟨stdBundleB.spkPub⟩ pA.1 ck0 ck1_key ck2_key ephA
          stA_pq1 stA_pq2)
    rwa [hmod_step] at hsend
  have hml_ok : SpqrSendMlKemOk realCrypto.F False otr1.pqrState :=
    Or.inr fun stPb pb st0 h1 h2 h3 =>
      let h := hNoMl stPb pb st0 h1 h2 h3; ⟨fun s hs => h.1 s hs, fun s hs => h.2 s hs⟩
  obtain ⟨hpre, heval, hcommit_ok, hout_lt, _⟩ := ratchetEnc_send_reachable_ok
    bug17ProtocolOps bug17StoresSpqrOps bug17Hops bug17StA2 stdMeA idA_key idB_key stdXA bug17GA2
    bug17Plaintext bug17SendSeed otr1 otr2
    (fun serAddrs => SignalMessage.new realCrypto.F protoSignalCodec currentVersion mk2.macKey
      serAddrs ephA.publicKey 1#32 0#32 ctext2 idA_key idB_key pqMsg2) sA2 1
    rfl bug17_stA2_in_domain hR2 hR3 (by decide) hpend2 hrem2 rfl rfl
    (by dsimp only [otr1, ck1]; decide) rfl rfl rfl rfl rfl rfl rfl rfl ⟨bug17HrmStack, rfl⟩
    hotr_eq (by rw [hsess2]; rfl) hotr_eval
    (fun serAddrs hser_le => signalMessage_new_len_le hpq2Len hser_le)
    hPan2_b (fun _ => hml_ok)
    (Or.inr fun stPb pb st0 h1 h2 h3 =>
      let h := hNoMl stPb pb st0 h1 h2 h3
      ⟨fun s hs => False.elim (h.1 s hs), fun s hs => False.elim (h.2 s hs)⟩)
    hnew_le hga2_eq
  refine ⟨hpre, rName, idB_key.publicKey.serialize, addressTextBytes rName rDev,
    CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => stdXA)
      { bug17GA2 with session := sA2 },
    _, heval, hcommit_ok, hout_lt, ?_, ?_, ?_⟩
  · unfold commitStoresEntries
    dsimp only [emptyStoresState]
    have hnil : ∀ d e, commitDirChanges d e [] = e := fun _ _ => rfl
    simp only [hnil]
    have hdec1 : LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes 1 = [0x31#8] := by
      rw [LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes]; decide
    have haddrB : addressTextBytes rName rDev = rName ++ [0x2e#8, 0x31#8] := by
      unfold addressTextBytes
      rw [show rDev.toNat = 1 from rfl, hdec1]; rfl
    rw [haddrB,
        commitDirChanges_single_ne _ sessionsDirBytes _ _ _ (by decide) (by decide),
        commitDirChanges_single_ne _ identitiesDirBytes _ _ _ (by decide) (by decide)]
    have hdg := (LibsignalBinary.Proofs.Cli.MainBridge3.dirGetOpt_pqInputsFor
      (W := realPEParams) (aA := partyAddress .A) (aB := partyAddress .B) (st := bug17StA2)
      (cmd := cmd) (extra := []) (coins := bug17SendSeed.toList) (stdin := bug17Plaintext)
      hpair hdom (by intro _ h; cases h) (by intro _ h; cases h)).2.1
    rw [← hfs0_eq] at hdg
    unfold LibsignalBinary.Proofs.Cli.StoresDefs.dirGetOpt at hdg
    have hp_eq : LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath []
        LibsignalBinary.Proofs.Cli.StoresDefs.idKeyPairFileBytes = idKeyPairPathBytes := by decide
    rw [hp_eq] at hdg
    have hme_eq : bug17StA2.me = stdMeA := rfl
    rw [hme_eq] at hdg
    cases hfe : fs0.entries (normalizePath (cStringOfBytes idKeyPairPathBytes)) with
    | none => rw [hfe] at hdg; dsimp only [LibsignalBinary.Proofs.Cli.StoresDefs.dirLookup] at hdg; cases hdg
    | some e =>
      cases e with
      | dir => rw [hfe] at hdg; dsimp only [LibsignalBinary.Proofs.Cli.StoresDefs.dirLookup] at hdg; cases hdg
      | file bs =>
        rw [hfe] at hdg; dsimp only [LibsignalBinary.Proofs.Cli.StoresDefs.dirLookup] at hdg
        split at hdg
        · exact congrArg (fun b => some (FsEntry.file b)) (Option.some.inj hdg)
        · cases hdg
  · have hcstr : cStringOfBytes idKeyPairPathBytes = "identity-key-pair" := by decide
    rw [hcstr]; rfl
  · have hlt := idKeyPair_encode_lt256 stdMeA.idPriv
    unfold bug17IdKeyPairBytes FILE_CAP; omega

end BugInjection.Proofs.Computational.Tier1b.Bug17Witness
