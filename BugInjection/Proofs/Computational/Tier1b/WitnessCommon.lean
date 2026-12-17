/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import BugInjection.Proofs.Computational.Tier1b.RoundtripRefute
public import BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps
public import Computational.Specifications.LibsignalCli.RealUnreachedPrims
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Init
import LibsignalBinary.Proofs.SpqrV1.InitFacts
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Pow8
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.PqFirstMessageSpqr
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import LibsignalBinary.Proofs.SpqrV1Sync.Codec.PbState
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.Cli.LinkPureLaws
import LibsignalBinary.Proofs.Cli.MainExec
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a1

/-!
# Shared Image-Free Computational Witness Helpers (`Tier1b.WitnessCommon`)

Factors the repeated witness machinery across `Tier1b/Bug*Witness` and `NatTail/*Witness`:
1. SPQR initial-state protobuf decoding (`.a2b` / `.b2a`) via `PbState.{spqrDecodeState_encodeState,
   decodeState_encodeState}` + `topStateTight_init`, plus `spqr_send_terminates_initA`,
   `spqr_send_of_pad64`, `spqr_sendPanicsB_of_send_some`, and V1/V2 `spqr::recv` fast paths.
2. Pure Curve25519/XEdDSA non-degeneracy lemmas and parametric kernel-OOM-free
   `initiateState` witness construction (`initiateState_of_initiateKeys_eq`,
   `initiateState_some_abstract`, `initiateState_some_real`, plus standard initiator bundle).
3. Shared `PqxdhPartyInSpecDomain` proofs (initiator, sessionless, responder),
   `SessionState.messageEncrypt`, `cmSerializedLen_preKey_le`, `decodeIdentityKey_ofSession_remote`,
   `Mut.exec` algebra, and `BinaryRefinementRefuted` carriers.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.Tier1b.WitnessCommon

open Arm64.Process (ElfImage bytesOfString)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.MLKEM (Mlkem768FromSeedTerminates)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519Dh x25519EncPt x25519EncT)
open CryptoGames.LibsignalSession (
  ChainKey Crypto GhostState IdentityKey KeyPair MessageType Mut OutgoingTripleRatchet
  PublicKey RatchetState SessionState ShaCompress SignalMessage SignalProtocolError
  TripleRatchet computeMac currentVersion initializeInitiatorSession
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator Direction PolynomialDecoder PqRatchetState PqRatchetStatePB
  States V1State decodeState initInner pbToPqRatchetState recv spqrAuthApi spqrDeps
  spqrHkdfWith spqrPolyApi spqrV1 spqrV1Init spqrV1Init_eq spqrV1_eq toSpqrModel
)
open CryptoVerification.E2E (
  Bytes LocalIdentity PEParams PreKeyBundleFields PreKeyMessageFields RecordExtras
  ResponderPreKeySecrets UnreachedPqxdhPrimitives djbKey honestBundle initiateInput
  initiateKemCoins initiateState initiateTapeLen initiatorRecordExtras keyPairOf kyberKey
  modelPrims ofU8 pqxdhSpqrSession realUnreachedPrims rootCreateChain_honest toU8 u8Vec
  vecU8 wirePrekey wireWhisper
)
open CryptoVerification.SignalSession (
  CliReachesSampleNttStuck Outcome PqKyberKey PqParty PqSignedKey PqxdhPartyInSpecDomain
  cliRun encodeDir fileCapBytes kyberRecordBytes partyAddress pqRecvInputs
  pqRecvPrekeyModel pqRecvWhisperModel pqxdhExpectedOutcome realCrypto realPEParams
  realPqxdhPrims signedRecordBytes stdinCapBytes
)
open CryptoVerification.SignalSession.FirstMessage (spqrPq_sendPanics_false_of_send_some)
open CryptoGames.LibsignalSM.Proofs.Correctness (
  KeyPair_generate_publicKey dh_base_ne_zero encT_injective
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (
  x25519Dh_inj x25519Dh_zero x25519RealizesDh_realCrypto
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Pow8 (realX25519_canon_base)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (
  realScalarAdd_len realXeddsaSign_correct
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  topStateTight_init topStateTight_length_le
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Cli.Coins (coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (coinsTapePad)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cmSerializedLen)
open LibsignalBinary.Proofs.Cli.MainBridge3 (reachPqFor_encodeRecord_le_1209331_of_eq)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  keyToBytes32_bytesToKey32 prostKey_len_one prostVarint_eq_encodeVarint
  prostVarint_len_one sendPanicsB_eq_sendPanicsPureB send_fst_coinsTapePad_64 varintAux_len_le
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  ReachablePqxdhSessionFor reachablePqxdhSessionFor_partyAddress_iff
)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (PksmNewBounded isSameAccountBool kemKeyPairOpt optKyberLen)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyOtrProto)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (curveKeyPairDecode serializeProtocolAddresses)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  evalGetIdentityKeyPair evalGetKyberPreKey evalGetLocalRegId evalGetSignedPreKey
  evalLoadSession evalPeerIdentity
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (StoresState addressTextBytes)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (SpqrSendMlKemOk)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps)
open LibsignalBinary.Proofs.Cli.RatchetDefs (ratchetEncDom ratchetEncEval ratchetEncFinish)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt (ratchetEncFullDom)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (handshakeProcessPrekeyEval)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval encodeSendWire resolveOwnAddress?)
open LibsignalBinary.Proofs.Cli.MainExecDefs (CommitStoresValid commitStoresEntries)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor addrOfParty pqInputsFor pqRecvInputsFor pqSendInputsFor
  pqSendInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  pqxdhSessionParamsFor_partyAddress serializeAddresses serializedAddressesFor_eq_serializeAddresses
  validAddressPair_partyAddress validCliAddress_partyAddress
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  isSameAccountBool_validPair reachPqFor_topStateTight serviceIdParse_validCliName
  validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  SessionDataBounded dirValidRead_pqInputsFor reachPqFor_session_clone_bounds
  sessionDataBounded_of_parts sessionDataParts_applyOtrProto sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_peer_session_fsView_for deserialize_djbKey evalLoadSession_pqInputsFor
  ext_dirValidRead_nil serializeAddrs_send_for storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecPre cliExecEval cliExec_valid_of_run cmdEffInput cmdIsSend cmdToCallVal
  cmdWithinStdinCap concreteHrmModelOps defaultHrmModelOps sessDeserBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (PoolSerializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (decodeVarint_spqr)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a1 (SessionDataDeserBounded encodeSessionStructure_step)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeDelimited encodePrevSessions encodeRecordStructure encodeSessionStructure sessEnc
)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (sessDec)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  keccakAbsorbFast keccakSqueezeBlocksFast arrayGetDFast_eq keccakAbsorbFast_eq
  keccakSqueezeBlocksFast_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs (parseRej12CandidatesFast)
open BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps (spqrStateNoEkSentCt1)
open BugInjection.Computational (
  BinaryRefinementRefuted binaryRefinementRefuted_of_not_correct
)

/-! ## 1. SPQR Initial-State Decoding (`.a2b` & `.b2a`) & Send/Recv Helpers -/

@[expose] def initPbA (ak rk mk : Bytes) : PqRatchetStatePB V1State :=
  { inner := some { innerState := some (.keysUnsampled
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) }
    versionNegotiation := some {
      authKey := ak, direction := 0#32, minVersion := 1#32,
      chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }
    chain := none }

@[expose] def initPd0 : PolynomialDecoder :=
  { ptsNeeded := 48#32, polys := 16#32, pts := List.replicate 16 [], isComplete := false }

@[expose] def initPbB (ak rk mk : Bytes) : PqRatchetStatePB V1State :=
  { inner := some { innerState := some (.noHeaderReceived {
      uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } }
      receivingHdr := some initPd0 }) }
    versionNegotiation := some {
      authKey := ak, direction := 1#32, minVersion := 1#32,
      chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }
    chain := none }

private def initPbOf (dir : CryptoGames.LibsignalSession.SpqrDirection) (ak rk mk : Bytes) :
    PqRatchetStatePB V1State :=
  match dir with | .a2b => initPbA ak rk mk | .b2a => initPbB ak rk mk

private theorem init_eq_encodeState (dir : CryptoGames.LibsignalSession.SpqrDirection) (pqr0 : BitVec 256) :
    let ak := keyToBytes32 pqr0
    let auth0 := Authenticator.new realCrypto.F ak 1#64
    (pqxdhSpqrSession realPEParams).init dir pqr0 =
      CryptoVerification.LibsignalSpqrV1.Proto.encodeState
        (pbToPqRatchetState (initPbOf dir ak auth0.rootKey auth0.macKey)) := by
  intro ak auth0
  obtain ⟨st, hok, hinit, _⟩ := spqrV1Init_eq realCrypto.F realPqxdhPrims.K dir pqr0
  change spqrV1Init realCrypto.F realPqxdhPrims.K dir pqr0 = _
  rw [hinit]
  have h1 : CryptoVerification.LibsignalSpqrV1.initialState
      (spqrDeps realCrypto.F realPqxdhPrims.K)
      (CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams false dir pqr0) =
      .ok ((spqrDeps realCrypto.F realPqxdhPrims.K).encodeState
        (initPbOf dir ak auth0.rootKey auth0.macKey)) := by
    cases dir <;> (
      unfold CryptoVerification.LibsignalSpqrV1.initialState
        CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams
        initInner CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic
      rfl)
  rw [h1] at hok; exact (Except.ok.inj hok).symm

private theorem init_len_lt64 (dir : CryptoGames.LibsignalSession.SpqrDirection) (pqr0 : BitVec 256) :
    ((pqxdhSpqrSession realPEParams).init dir pqr0).length < 2 ^ 64 := by
  have hle : (spqrV1Init realCrypto.F realPqxdhPrims.K dir pqr0).length ≤ 286196 :=
    topStateTight_length_le _ _ (topStateTight_init realCrypto.F realPqxdhPrims.K dir pqr0)
  exact Nat.lt_of_le_of_lt hle (by decide)

private theorem decodeState_of_encode_some {pb : PqRatchetStatePB V1State} {v1 : V1State}
    (hinner : pb.inner = some v1)
    (hlt : (CryptoVerification.LibsignalSpqrV1.Proto.encodeState (pbToPqRatchetState pb)).length < 2 ^ 64) :
    decodeState (spqrDeps realCrypto.F realPqxdhPrims.K)
      (CryptoVerification.LibsignalSpqrV1.Proto.encodeState (pbToPqRatchetState pb)) = .ok pb := by
  have hne : (CryptoVerification.LibsignalSpqrV1.Proto.encodeState (pbToPqRatchetState pb)).isEmpty =
      false := by
    by_cases he : (CryptoVerification.LibsignalSpqrV1.Proto.encodeState (pbToPqRatchetState pb)).isEmpty = true
    · have hnil := CryptoVerification.SpqrV1Sync.Codec.encodeState_eq_nil (pbToPqRatchetState pb) hlt
        (List.isEmpty_iff.mp he)
      have hi := congrArg PqRatchetState.inner hnil
      simp [pbToPqRatchetState, hinner] at hi
    · exact Bool.eq_false_iff.mpr he
  have hdec := CryptoVerification.SpqrV1Sync.Codec.decodeState_encodeState (pbToPqRatchetState pb) hlt
  dsimp only [decodeState, spqrDeps]
  rw [hne, hdec]; cases pb with | mk i v c => dsimp only at hinner; subst hinner; rfl

theorem spqrDecodeState_initA (pqr0 : BitVec 256) :
    let ak := keyToBytes32 pqr0
    let auth0 := Authenticator.new realCrypto.F ak 1#64
    CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) =
      .ok (pbToPqRatchetState (initPbA ak auth0.rootKey auth0.macKey)) := by
  intro ak auth0
  have heq := init_eq_encodeState .a2b pqr0
  have hlt := init_len_lt64 .a2b pqr0
  rw [heq] at hlt ⊢
  exact CryptoVerification.SpqrV1Sync.Codec.spqrDecodeState_encodeState _ hlt

theorem decodeState_initA (pqr0 : BitVec 256) :
    let auth0 := Authenticator.new realCrypto.F (keyToBytes32 pqr0) 1#64
    decodeState (spqrDeps realCrypto.F realPqxdhPrims.K)
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) =
      .ok (initPbA (keyToBytes32 pqr0) auth0.rootKey auth0.macKey) := by
  intro auth0
  have heq := init_eq_encodeState .a2b pqr0; have hlt := init_len_lt64 .a2b pqr0
  rw [heq] at hlt ⊢; exact decodeState_of_encode_some rfl hlt

theorem decodeState_initB (pqr0 : BitVec 256) :
    let auth0 := Authenticator.new realCrypto.F (keyToBytes32 pqr0) 1#64
    decodeState (spqrDeps realCrypto.F realPqxdhPrims.K)
      ((pqxdhSpqrSession realPEParams).init .b2a pqr0) =
      .ok (initPbB (keyToBytes32 pqr0) auth0.rootKey auth0.macKey) := by
  intro auth0
  have heq := init_eq_encodeState .b2a pqr0; have hlt := init_len_lt64 .b2a pqr0
  rw [heq] at hlt ⊢; exact decodeState_of_encode_some rfl hlt

private theorem spqrStateNoEkSentCt1_init (dir : CryptoGames.LibsignalSession.SpqrDirection)
    (pqr0 : BitVec 256) :
    spqrStateNoEkSentCt1 realCrypto.F realPqxdhPrims.K
      ((pqxdhSpqrSession realPEParams).init dir pqr0) := by
  intro statePb pb st0 hdec hinner hfrom s hs
  cases dir with
  | a2b =>
    rw [decodeState_initA pqr0] at hdec; injection hdec with hstPb; subst hstPb
    dsimp only [initPbA] at hinner; injection hinner with hpb; subst hpb; subst hs
    unfold States.from_pb at hfrom; dsimp only [States.from_pb] at hfrom; cases hfrom
  | b2a =>
    rw [decodeState_initB pqr0] at hdec; injection hdec with hstPb; subst hstPb
    dsimp only [initPbB] at hinner; injection hinner with hpb; subst hpb; subst hs
    unfold States.from_pb at hfrom; dsimp only [States.from_pb] at hfrom; cases hfrom

theorem spqrStateNoEkSentCt1_initA (pqr0 : BitVec 256) :
    spqrStateNoEkSentCt1 realCrypto.F realPqxdhPrims.K
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) := spqrStateNoEkSentCt1_init .a2b pqr0

theorem spqrStateNoEkSentCt1_initB (pqr0 : BitVec 256) :
    spqrStateNoEkSentCt1 realCrypto.F realPqxdhPrims.K
      ((pqxdhSpqrSession realPEParams).init .b2a pqr0) := spqrStateNoEkSentCt1_init .b2a pqr0

theorem spqr_send_terminates_initA {seed : List.Vector (BitVec 8) 64}
    (hterm : Mlkem768FromSeedTerminates seed) (pqr0 : BitVec 256) :
    SpqrSendSampleNttTerminates realCrypto.F
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0)
      (coinsTapePad seed.toList) := by
  intro stPb pb st0 hdec hinner hfrom
  rw [spqrDecodeState_initA pqr0] at hdec; injection hdec with hstPb; subst hstPb
  dsimp only [pbToPqRatchetState, initPbA] at hinner
  injection hinner with hpb; injection hpb with hpb'; subst hpb'
  constructor
  · intro _ _
    have hdraw : (coinsDraw (coinsTapePad seed.toList) 64).1 = seed.toList := by
      unfold coinsDraw coinsTapePad; simp
    have hvec : (⟨(coinsDraw (coinsTapePad seed.toList) 64).1,
        coinsDraw_fst_length (coinsTapePad seed.toList) 64⟩ : List.Vector (BitVec 8) 64) = seed :=
      List.Vector.eq _ _ hdraw
    rw [hvec]; exact hterm
  · intro s hs; subst hs; unfold States.from_pb at hfrom; dsimp only at hfrom; cases hfrom

theorem spqr_send_of_pad64 (F : ShaCompress) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (st r : Bytes) (hr : 64 ≤ r.length)
    {res : Option (Bytes × Option (List.Vector (BitVec 8) 32) × Bytes)}
    (h : (spqrV1 F K).send st (coinsTapePad r) = res) :
    (spqrV1 F K).send st r = res := by
  have hEq := send_fst_coinsTapePad_64 F K st r hr
  rw [spqrV1_eq] at h ⊢; dsimp only [toSpqrModel] at h ⊢; rwa [← hEq]

theorem spqr_send_to_pad64 (F : ShaCompress) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (st r : Bytes) (hr : 64 ≤ r.length)
    {res : Option (Bytes × Option (List.Vector (BitVec 8) 32) × Bytes)}
    (h : (spqrV1 F K).send st r = res) :
    (spqrV1 F K).send st (coinsTapePad r) = res := by
  have hEq := send_fst_coinsTapePad_64 F K st r hr
  rw [spqrV1_eq] at h ⊢; dsimp only [toSpqrModel] at h ⊢; rwa [hEq]

theorem spqr_sendPanicsB_of_send_some (W : PEParams) (st r : Bytes) (hr : 64 ≤ r.length)
    {res : Bytes × Option (List.Vector (BitVec 8) 32) × Bytes}
    (h : (pqxdhSpqrSession W).send st r = some res) :
    CryptoVerification.LibsignalSpqrV1.sendPanicsB (spqrDeps W.C.F W.Q.K) (spqrHkdfWith W.C.F)
      st (coinsTapePad r) = false := by
  have hPan := spqrPq_sendPanics_false_of_send_some W st r h
  have hEq := send_fst_coinsTapePad_64 W.C.F W.Q.K st r hr
  rw [sendPanicsB_eq_sendPanicsPureB]; unfold CryptoVerification.LibsignalSpqrV1.sendPanicsPureB
  rw [hEq]
  dsimp only [pqxdhSpqrSession, CryptoVerification.LibsignalSpqrV1.spqrV1Session,
    CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith] at hPan
  rw [spqrV1_eq] at hPan; exact hPan

theorem spqr_recv_v2_preamble_ok (pqr0 : BitVec 256) :
    ∃ st1 : List (BitVec 8),
      recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) [0x02#8, 0x01#8, 0x00#8] =
      .ok { state := st1, key := some [] } := by
  have hpre : CryptoVerification.LibsignalSpqrV1.msgPreamble [0x02#8, 0x01#8, 0x00#8] =
      .ok { version := 2#8, epoch := 1#64, index := 0#32, remaining := [] } := rfl
  unfold recv; rw [hpre]
  dsimp only [CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError, Bind.bind, Except.bind]
  rw [decodeState_initA pqr0]
  dsimp only [initPbA, CryptoVerification.LibsignalSpqrV1.stateVersion,
    CryptoVerification.LibsignalSpqrV1.Version.toU8,
    CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError, Bind.bind, Except.bind]
  simp only [show ((2#8 : BitVec 8) > 1#8) = true from by decide,
    show ((2#8 : BitVec 8) < (1#32 : BitVec 32).truncate 8) = false from by decide,
    show ((2#8 : BitVec 8) != 1#8 && !true) = false from by decide,
    show ((1#8 : BitVec 8) == 0#8) = false from by decide, Bool.false_eq_true, ↓reduceIte]
  unfold CryptoVerification.LibsignalSpqrV1.chainFrom
    CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation
    CryptoVerification.LibsignalSpqrV1.Chain.new
  dsimp only [CryptoVerification.LibsignalSpqrV1.Direction.fromI32?,
    CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError,
    CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp only [beq_self_eq_true, ↓reduceIte, CryptoVerification.LibsignalSpqrV1.Chain.recvKey]
  exact ⟨_, rfl⟩

theorem spqr_recv_v1_empty_ok (pqr0 : BitVec 256) :
    ∃ st1 : Bytes,
      (pqxdhSpqrSession realPEParams).recv
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) [1#8, 1#8, 0#8, 0#8] = .ok (st1, none) ∧
      (pqxdhSpqrSession realPEParams).recvPanics
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) [1#8, 1#8, 0#8, 0#8] = false := by
  have hraw : ∃ st1,
      recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) [1#8, 1#8, 0#8, 0#8] =
      .ok { state := st1, key := none } := by
    have hpre : CryptoVerification.LibsignalSpqrV1.msgPreamble [1#8, 1#8, 0#8, 0#8] =
        .ok { version := 1#8, epoch := 1#64, index := 0#32, remaining := [0#8] } := rfl
    unfold recv; rw [hpre]
    dsimp only [CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError, Bind.bind, Except.bind]
    rw [decodeState_initA pqr0]
    simp only [CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult,
      CryptoVerification.LibsignalSpqrV1.stateVersion, initPbA,
      CryptoVerification.LibsignalSpqrV1.Version.toU8, spqrDeps,
      CryptoVerification.LibsignalSpqrV1.Message.deserialize,
      CryptoVerification.LibsignalSpqrV1.MessageType.tryFromU8,
      States.from_pb, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb,
      States.recv, CryptoVerification.LibsignalSpqrV1.chainFrom,
      CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation,
      CryptoVerification.LibsignalSpqrV1.Direction.fromI32?,
      CryptoVerification.LibsignalSpqrV1.Chain.new,
      CryptoVerification.LibsignalSpqrV1.Chain.recvKey,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    have h1 : ((1#8 : BitVec 8) < (1#32 : BitVec 32).truncate 8) = false := by decide
    have h2 : ((1#8 : BitVec 8) != 1#8 && !true) = false := by decide
    have h3 : ((1#8 : BitVec 8) == 0#8) = false := by decide
    have h4 : ((1#8 : BitVec 8) > 1#8) = false := by decide
    have h6 : (0#8 == (0#8 : BitVec 8)) = true := by decide
    have h7 : (0#32 == (0#32 : BitVec 32)) = true := by decide
    simp only [h1, h2, h3, h4, h6, h7, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]
    exact ⟨_, rfl⟩
  obtain ⟨st1, hrec⟩ := hraw
  have hinit_eq : (pqxdhSpqrSession realPEParams).init .a2b pqr0 =
      spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqr0 := rfl
  rw [hinit_eq] at hrec
  refine ⟨st1, ?_, ?_⟩ <;> (
    unfold pqxdhSpqrSession CryptoVerification.LibsignalSpqrV1.spqrV1Session
    rw [spqrV1_eq]
    dsimp only [CryptoVerification.LibsignalSpqrV1.spqrV1Assembled, toSpqrModel,
      CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith,
      CryptoVerification.LibsignalSpqrV1.recvPanicsB]
    rw [show realPEParams.C.F = realCrypto.F from rfl,
      show realPEParams.Q.K = realPqxdhPrims.K from rfl, hrec]; try rfl)

/-! ## 2. Pure Curve25519 / XEdDSA / Parametric `initiateState` Witness -/

theorem realCrypto_x25519_ne_zero (a b : List.Vector (BitVec 8) 32) :
    realPEParams.C.X (clampScalar a) (realPEParams.C.pubKey (clampScalar b)) ≠
      List.Vector.replicate 32 0#8 := by
  intro heq
  let kA := bytesToKey32 (clampScalar a).toList
  let kB := bytesToKey32 b.toList
  have hkv (v : List.Vector (BitVec 8) 32) :
      CryptoGames.Ratchet.keyToBytesVec32 (bytesToKey32 v.toList) = v :=
    List.Vector.eq _ _ (keyToBytes32_bytesToKey32 v.2)
  have hX := x25519RealizesDh_realCrypto
  have hpub : realPEParams.C.pubKey (clampScalar b) =
      (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := by
    have h1 := KeyPair_generate_publicKey hX kB
    change (⟨realPEParams.C.pubKey (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 kB))⟩ :
      PublicKey) = _ at h1
    rw [hkv b] at h1; exact congrArg PublicKey.bytes h1
  have hdh : realPEParams.C.X (clampScalar a) (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes =
      (x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base))).bytes := by
    have h2 := hX.1.hook kA (x25519Dh.dh kB x25519Dh.base)
    have hvec32 (v : List.Vector (BitVec 8) 32) :
        CryptoGames.Ratchet.LibsignalInst.vec32 v.toList = v := by
      apply List.Vector.eq; apply List.ext_getElem
      · simp [CryptoGames.Ratchet.LibsignalInst.vec32]
      · intro i hi1 hi2; simp [CryptoGames.Ratchet.LibsignalInst.vec32]
    have hka : CryptoGames.Ratchet.LibsignalInst.vec32 (keyToBytes32 kA) = clampScalar a := by
      dsimp only [kA]
      rw [keyToBytes32_bytesToKey32 (List.Vector.toList_length (clampScalar a))]
      exact hvec32 (clampScalar a)
    have hkb_vec : CryptoGames.Ratchet.LibsignalInst.vec32 (x25519EncPt (x25519Dh.dh kB x25519Dh.base)) =
        (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := hvec32 _
    apply List.Vector.eq; rw [← hka, ← hkb_vec, h2]; rfl
  rw [hpub, hdh] at heq
  have hzero : x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base)) = x25519EncT 0 :=
    congrArg PublicKey.mk heq
  have h0 := encT_injective hX hzero
  rw [← x25519Dh_zero kA] at h0
  exact dh_base_ne_zero hX kB (x25519Dh_inj kA h0)

theorem realXeddsaSign_len64 (sk m r : List UInt8) :
    (CryptoGames.XEdDSA.realXeddsaSign sk m r).length = 64 := by
  have hcomp : ∀ pt, (CryptoGames.XEdDSA.realXeddsaPrims.compress pt).length = 32 := fun pt => by
    change ((VerifiedLibraries.Common.encodeEd pt).map UInt8.ofBitVec).length = 32
    simp [VerifiedLibraries.Common.encodeEd, VerifiedLibraries.Common.natToLeBytes]
  have hadd : ∀ a b, (CryptoGames.XEdDSA.realXeddsaPrims.scalarAdd a b).length = 32 :=
    realScalarAdd_len
  unfold CryptoGames.XEdDSA.realXeddsaSign; dsimp only; simp [hcomp, hadd]

theorem vecU8_u8Vec_of_len {n : Nat} {bs : List UInt8} (h : bs.length = n) :
    vecU8 (u8Vec n bs) = bs := by
  have hlen : (ofU8 bs).length = n := by simp [h]
  simp [vecU8, u8Vec, CryptoVerification.E2E.fitVec, List.Vector.toList, hlen]

theorem vecU8_realXeddsaSignVec (sk : List.Vector (BitVec 8) 32) (m : List (BitVec 8))
    (r : List.Vector (BitVec 8) 64) :
    vecU8 (CryptoGames.XEdDSA.realXeddsaSignVec sk m r) =
      CryptoGames.XEdDSA.realXeddsaSign (vecU8 sk) (toU8 m) (vecU8 r) :=
  vecU8_u8Vec_of_len (realXeddsaSign_len64 _ _ _)

theorem honestBundle_signaturesVerify_real (meB : LocalIdentity) (kB : ResponderPreKeySecrets) :
    let X := realUnreachedPrims (fun _ => (List.replicate 1568 0, List.replicate 3168 0))
    let spkSig := CryptoGames.XEdDSA.realXeddsaSignVec meB.idPriv
      (djbKey (keyPairOf realPEParams.C kB.spkPriv).publicKey.bytes) (List.Vector.replicate 64 0#8)
    let klrSig := CryptoGames.XEdDSA.realXeddsaSignVec meB.idPriv
      (kyberKey kB.kpkPub) (List.Vector.replicate 64 0#8)
    (honestBundle realPEParams.C meB kB spkSig klrSig).signaturesVerify X realPEParams = true := by
  intro X spkSig klrSig
  have hik_pk : vecU8 (keyPairOf realPEParams.C meB.idPriv).publicKey.bytes =
      X.sigPkGen (vecU8 meB.idPriv) := by
    change vecU8 (CryptoGames.RFC7748.x25519PubFromSecretRef (clampScalar meB.idPriv)) =
      vecU8 (CryptoGames.RFC7748.x25519PubFromSecretRef (clampScalar (u8Vec 32 (vecU8 meB.idPriv))))
    rw [CryptoVerification.E2E.u8Vec_vecU8]
  unfold PreKeyBundleFields.signaturesVerify; rw [Bool.and_eq_true]
  dsimp only [honestBundle, spkSig, klrSig, initiateInput]
  rw [vecU8_realXeddsaSignVec, vecU8_realXeddsaSignVec, hik_pk]
  have hec : SignalPqxdh.encodeEC (vecU8 (keyPairOf realPEParams.C kB.spkPriv).publicKey.bytes) =
      toU8 (djbKey (keyPairOf realPEParams.C kB.spkPriv).publicKey.bytes) := rfl
  have hkem : SignalPqxdh.encodeKEM (vecU8 kB.kpkPub) = toU8 (kyberKey kB.kpkPub) := rfl
  rw [hec, hkem]
  exact ⟨realXeddsaSign_correct _ _ _ _, realXeddsaSign_correct _ _ _ _⟩

theorem x25519_ne_zero_modelPrims (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (hXnz : ∀ a b : List.Vector (BitVec 8) 32,
      W.C.X (clampScalar a) (W.C.pubKey (clampScalar b)) ≠ List.Vector.replicate 32 0#8)
    (a : List UInt8) (b : List.Vector (BitVec 8) 32) :
    ((modelPrims X W).x25519 a (vecU8 (W.C.pubKey (clampScalar b))) != List.replicate 32 0) =
      true := by
  apply bne_iff_ne.mpr; intro h0
  have h1 : (modelPrims X W).x25519 a (vecU8 (W.C.pubKey (clampScalar b))) =
      vecU8 (W.C.X (clampScalar (u8Vec 32 a)) (W.C.pubKey (clampScalar b))) := by
    dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims]
    rw [CryptoVerification.E2E.u8Vec_vecU8]
  rw [h1] at h0
  have h0' : u8Vec 32 (List.replicate 32 0) = List.Vector.replicate 32 0#8 := by
    have hrep : vecU8 (List.Vector.replicate 32 (0#8 : BitVec 8)) = List.replicate 32 0 := by decide
    rw [← hrep, CryptoVerification.E2E.u8Vec_vecU8]
  have hv := congrArg (u8Vec 32) h0
  rw [CryptoVerification.E2E.u8Vec_vecU8, h0'] at hv
  exact hXnz (u8Vec 32 a) b hv

/-- Kernel-OOM-free bridge from `initiateKeys = some (dk, hdr)` to `initiateState = some (xA, gA)`,
abstracted over `(X, W)` so concrete primitives are never reduced by the kernel. -/
theorem initiateState_of_initiateKeys_eq
    (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (meA meB : LocalIdentity) (kB : ResponderPreKeySecrets)
    (spkSig klrSig : List.Vector (BitVec 8) 64)
    (tInit : List.Vector (BitVec 8) initiateTapeLen)
    (dk : SignalPqxdh.DRKey) (hdr : SignalPqxdh.HandshakeHdr)
    (hIK : SignalPqxdh.Model.initiateKeys (modelPrims X W)
      (initiateInput W meA (honestBundle W.C meB kB spkSig klrSig) tInit) = some (dk, hdr))
    (hXnz : ∀ a b : List.Vector (BitVec 8) 32,
      W.C.X (clampScalar a) (W.C.pubKey (clampScalar b)) ≠ List.Vector.replicate 32 0#8) :
    let bundleB := honestBundle W.C meB kB spkSig klrSig
    ∃ (xA : RecordExtras) (gA : GhostState Bytes)
      (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState X W .A meA bundleB tInit = some (xA, gA) ∧
      gA.party = .A ∧ gA.epoch = 0 ∧ gA.chainEpochs = [0] ∧
      gA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf W.C meA.idPriv).publicKey⟩
            ⟨⟨bundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession W).init .a2b pqr0)).addReceiverChain
          ⟨bundleB.spkPub⟩ ⟨bytesToKey32 (ofU8 dk.chainKey), 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage := by
  intro bundleB
  set rk0 := bytesToKey32 (ofU8 dk.rootKey)
  set ck0 := bytesToKey32 (ofU8 dk.chainKey)
  set pqr0 := bytesToKey32 (ofU8 dk.pqrKey)
  set coinsA := bytesToKey32 ((tInit.toList.drop 160).take 32)
  set ephA := KeyPair.generate W.C coinsA
  set pA := CryptoGames.Ratchet.rootKdf W.C.F rk0
    (W.C.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 coinsA))
      (W.C.pubKey (clampScalar kB.spkPriv))).toList
  set idA_key : IdentityKey := ⟨(keyPairOf W.C meA.idPriv).publicKey⟩
  set idB_key : IdentityKey := ⟨⟨bundleB.idPub⟩⟩
  set sA0 := (((SessionState.new currentVersion idA_key idB_key pA.1
    ((pqxdhSpqrSession W).init .a2b pqr0)).addReceiverChain
    ⟨bundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
    ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage
  refine ⟨initiatorRecordExtras meA bundleB ⟨u8Vec 32 hdr.ekAPk⟩ (u8Vec 1568 hdr.kemCt),
    ⟨.A, sA0, 0, [0]⟩, pA, pqr0, ephA, ?_, rfl, rfl, rfl, rfl⟩
  unfold initiateState; rw [hIK]; dsimp only
  have hInitSess :
      initializeInitiatorSession W.C (pqxdhSpqrSession W) idA_key idB_key
        ⟨bundleB.spkPub⟩ rk0 ck0 pqr0 coinsA =
      .ok (((SessionState.new currentVersion idA_key idB_key pA.1
        ((pqxdhSpqrSession W).init .a2b pqr0)).addReceiverChain
        ⟨bundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩) := by
    dsimp only [initializeInitiatorSession, KeyPair.generate, bundleB, honestBundle, keyPairOf, pA]
    rw [rootCreateChain_honest W.C hXnz rk0 (CryptoGames.Ratchet.keyToBytesVec32 coinsA) kB.spkPriv]
    rfl
  rw [hInitSess]

/-- Parametric `initiateKeys` existence proof abstracted over `(X, W)`. -/
theorem initiateKeys_some_abstract
    (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (meA meB : LocalIdentity) (kB : ResponderPreKeySecrets)
    (spkSig klrSig : List.Vector (BitVec 8) 64)
    (tInit : List.Vector (BitVec 8) initiateTapeLen)
    (hopk : kB.opk = none)
    (hsigs : (honestBundle W.C meB kB spkSig klrSig).signaturesVerify X W = true)
    (hXnz : ∀ a b : List.Vector (BitVec 8) 32,
      W.C.X (clampScalar a) (W.C.pubKey (clampScalar b)) ≠ List.Vector.replicate 32 0#8) :
    let bundleB := honestBundle W.C meB kB spkSig klrSig
    let P := modelPrims X W
    let inp := initiateInput W meA bundleB tInit
    ∃ hdr, SignalPqxdh.Model.initiateKeys P inp =
      some (P.hkdfDerive96 (SignalPqxdh.buildSecrets
        (P.x25519 inp.ikASk inp.bundle.spkB) (P.x25519 inp.ekASk inp.bundle.ikB)
        (P.x25519 inp.ekASk inp.bundle.spkB) none
        (vecU8 (W.Q.encaps kB.kpkPub (initiateKemCoins tInit)).2)), hdr) := by
  intro bundleB P inp
  have hsigs' := (Bool.and_eq_true _ _).mp hsigs
  have hsig1 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeEC inp.bundle.spkB)
      inp.bundle.spkSig = true := hsigs'.1
  have hsig2 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB)
      inp.bundle.pqspkSig = true := hsigs'.2
  have henc : P.kemEncaps inp.bundle.pqspkB inp.kemCoins =
      some (vecU8 (W.Q.encaps kB.kpkPub (initiateKemCoins tInit)).2,
            vecU8 (W.Q.encaps kB.kpkPub (initiateKemCoins tInit)).1) := by
    dsimp only [P, inp, initiateInput, bundleB, honestBundle, modelPrims,
      CryptoVerification.E2E.blockLevelPrims]
    simp only [CryptoVerification.E2E.vecU8_length, SignalPqxdh.kyberPkLen,
      beq_self_eq_true, ↓reduceIte, CryptoVerification.E2E.u8Vec_vecU8]
  have hdh1 : (P.x25519 inp.ikASk inp.bundle.spkB != List.replicate 32 0) = true :=
    x25519_ne_zero_modelPrims X W hXnz inp.ikASk kB.spkPriv
  have hdh2 : (P.x25519 inp.ekASk inp.bundle.ikB != List.replicate 32 0) = true :=
    x25519_ne_zero_modelPrims X W hXnz inp.ekASk meB.idPriv
  have hdh3 : (P.x25519 inp.ekASk inp.bundle.spkB != List.replicate 32 0) = true :=
    x25519_ne_zero_modelPrims X W hXnz inp.ekASk kB.spkPriv
  have hopk_none : Option.map (fun x => P.x25519 inp.ekASk x.2) inp.bundle.opkB? = none := by
    dsimp only [inp, initiateInput, bundleB, honestBundle]; rw [hopk]; rfl
  unfold SignalPqxdh.Model.initiateKeys
  simp only [bind, Option.bind, guard, Pure.pure, hsig1, hsig2, henc, hdh1, hdh2, hdh3,
    ↓reduceIte, show inp.trustedPeer = true from rfl, hopk_none]
  exact ⟨_, rfl⟩

/-- Parametric `initiateState` existence proof abstracted over `(X, W)`. -/
theorem initiateState_some_abstract
    (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (meA meB : LocalIdentity) (kB : ResponderPreKeySecrets)
    (spkSig klrSig : List.Vector (BitVec 8) 64)
    (tInit : List.Vector (BitVec 8) initiateTapeLen)
    (hopk : kB.opk = none)
    (hsigs : (honestBundle W.C meB kB spkSig klrSig).signaturesVerify X W = true)
    (hXnz : ∀ a b : List.Vector (BitVec 8) 32,
      W.C.X (clampScalar a) (W.C.pubKey (clampScalar b)) ≠ List.Vector.replicate 32 0#8) :
    let bundleB := honestBundle W.C meB kB spkSig klrSig
    ∃ (xA : RecordExtras) (gA : GhostState Bytes)
      (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (ck0 pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState X W .A meA bundleB tInit = some (xA, gA) ∧
      gA.party = .A ∧ gA.epoch = 0 ∧
      gA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf W.C meA.idPriv).publicKey⟩
            ⟨⟨bundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession W).init .a2b pqr0)).addReceiverChain
          ⟨bundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage := by
  intro bundleB
  set P := modelPrims X W
  set inp := initiateInput W meA bundleB tInit
  set dk := P.hkdfDerive96 (SignalPqxdh.buildSecrets
    (P.x25519 inp.ikASk inp.bundle.spkB) (P.x25519 inp.ekASk inp.bundle.ikB)
    (P.x25519 inp.ekASk inp.bundle.spkB) none
    (vecU8 (W.Q.encaps kB.kpkPub (initiateKemCoins tInit)).2))
  obtain ⟨hdr, hIK⟩ := initiateKeys_some_abstract X W meA meB kB spkSig klrSig tInit hopk hsigs hXnz
  obtain ⟨xA, gA, pA, pqr0, ephA, hi, hp, he, _, hs⟩ :=
    initiateState_of_initiateKeys_eq X W meA meB kB spkSig klrSig tInit dk hdr hIK hXnz
  exact ⟨xA, gA, pA, bytesToKey32 (ofU8 dk.chainKey), pqr0, ephA, hi, hp, he, hs⟩

theorem initiateState_some_real
    (meA meB : LocalIdentity) (kB : ResponderPreKeySecrets)
    (tInit : List.Vector (BitVec 8) initiateTapeLen)
    (hopk : kB.opk = none) :
    let X := realUnreachedPrims (fun _ => (List.replicate 1568 0, List.replicate 3168 0))
    let spkSig := CryptoGames.XEdDSA.realXeddsaSignVec meB.idPriv
      (djbKey (keyPairOf realPEParams.C kB.spkPriv).publicKey.bytes) (List.Vector.replicate 64 0#8)
    let klrSig := CryptoGames.XEdDSA.realXeddsaSignVec meB.idPriv
      (kyberKey kB.kpkPub) (List.Vector.replicate 64 0#8)
    let bundleB := honestBundle realPEParams.C meB kB spkSig klrSig
    ∃ (xA : RecordExtras) (gA : GhostState Bytes)
      (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (ck0 pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState X realPEParams .A meA bundleB tInit = some (xA, gA) ∧
      gA.party = .A ∧ gA.epoch = 0 ∧
      gA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf realPEParams.C meA.idPriv).publicKey⟩
            ⟨⟨bundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨bundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage :=
  initiateState_some_abstract _ realPEParams meA meB kB _ _ tInit hopk
    (honestBundle_signaturesVerify_real meB kB) realCrypto_x25519_ne_zero

/-! ## 3. Shared Domain-Validity, Length Bounds, `messageEncrypt`, & `Mut.exec` -/

theorem idKeyPair_encode_lt256 (priv : List.Vector (BitVec 8) 32) :
    (CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
      ⟨djbKey (keyPairOf realPEParams.C priv).publicKey.bytes, priv.toList⟩).length < 256 := by
  have hlen1 : (djbKey (keyPairOf realPEParams.C priv).publicKey.bytes).length = 33 := by
    simp [djbKey, List.Vector.toList_length]
  have hlen2 : priv.toList.length = 32 := List.Vector.toList_length _
  have hne1 : djbKey (keyPairOf realPEParams.C priv).publicKey.bytes ≠ [] := by
    intro h0; simp [h0] at hlen1
  have hne2 : priv.toList ≠ [] := by intro h0; simp [h0] at hlen2
  dsimp only [CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode,
    CryptoVerification.RecordCodecs.encodeProto3BytesField]
  simp only [hne1, hne2, ↓reduceIte, CryptoVerification.LibsignalProtoCodec.encodeBytesField,
    List.length_append, hlen1, hlen2]
  decide

theorem signedPreKeyRecord_encode_len_le (id : BitVec 32) (pub priv sig : List (BitVec 8))
    (ts : BitVec 64) (hpub : pub.length ≤ 2000) (hpriv : priv.length ≤ 4000)
    (hsig : sig.length ≤ 100) :
    (CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure.encode
      ⟨id, pub, priv, sig, ts⟩).length ≤ 10000 := by
  have hvl (v : BitVec 64) : (CryptoVerification.LibsignalProtoCodec.encodeVarint v).length ≤ 10 :=
    CryptoVerification.E2E.encodeVarint_length_le v
  have hkey (t : Nat) (wt : CryptoVerification.LibsignalProtoCodec.WireType) :
      (CryptoVerification.LibsignalProtoCodec.encodeKey t wt).length ≤ 10 := hvl _
  have hbf (t : Nat) (bs : List (BitVec 8)) :
      (CryptoVerification.RecordCodecs.encodeProto3BytesField t bs).length ≤ bs.length + 20 := by
    unfold CryptoVerification.RecordCodecs.encodeProto3BytesField
    split
    · simp
    · unfold CryptoVerification.LibsignalProtoCodec.encodeBytesField
      have := hkey t .lengthDelimited; have := hvl (BitVec.ofNat 64 bs.length)
      simp only [List.length_append]; omega
  have hu32 (t : Nat) (v : BitVec 32) :
      (CryptoVerification.RecordCodecs.encodeProto3Uint32Field t v).length ≤ 20 := by
    unfold CryptoVerification.RecordCodecs.encodeProto3Uint32Field
    split
    · simp
    · unfold CryptoVerification.LibsignalProtoCodec.encodeUint32Field
      have := hkey t .varint; have := hvl (v.zeroExtend 64)
      simp only [List.length_append]; omega
  have hf64 (t : Nat) (v : BitVec 64) :
      (CryptoVerification.RecordCodecs.encodeProto3Fixed64Field t v).length ≤ 18 := by
    unfold CryptoVerification.RecordCodecs.encodeProto3Fixed64Field
    split
    · simp
    · unfold CryptoVerification.RecordCodecs.le64Bytes
      have := hkey t .sixtyFourBit
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
  unfold CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure.encode
  simp only [List.length_append]
  have := hu32 1 id; have := hbf 2 pub; have := hbf 3 priv; have := hbf 4 sig; have := hf64 5 ts
  omega

private theorem partyAddress_text_len_le (p : Party) :
    (CryptoVerification.SignalSession.textBytes (partyAddress p).text).length ≤ 8184 := by
  have hv := LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress p
  rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.textBytes_validCliAddress hv,
    bytesOfString, List.length_map, String.length_toList]
  have := (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length hv).2; omega

private theorem pqParty_file_ok (name : String) (bs : List (BitVec 8)) (hle : bs.length ≤ 1209331) :
    (name, bs).2.length < 2 ^ 31 ∧
      ((∀ i : BitVec 32, (name, bs).1 ≠ CryptoVerification.SignalSession.baseKeysFile i) →
        (name, bs).2.length ≤ fileCapBytes) := by
  have hcap : fileCapBytes = 2097152 := rfl
  exact ⟨by dsimp only; omega, fun _ => by dsimp only; omega⟩

private theorem pqParty_base3_ok (p : Party) (me : LocalIdentity) {f : String × List (BitVec 8)}
    (hf : f = (CryptoVerification.SignalSession.addressFile,
        CryptoVerification.SignalSession.textBytes (partyAddress p).text) ∨
      f = (CryptoVerification.SignalSession.identityKeyPairFile,
        CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
          ⟨djbKey (keyPairOf realPEParams.C me.idPriv).publicKey.bytes, me.idPriv.toList⟩) ∨
      f = (CryptoVerification.SignalSession.registrationIdFile,
        CryptoVerification.SignalSession.le32 me.regId)) :
    f.2.length < 2 ^ 31 ∧
      ((∀ i : BitVec 32, f.1 ≠ CryptoVerification.SignalSession.baseKeysFile i) →
        f.2.length ≤ fileCapBytes) := by
  rcases hf with rfl | rfl | rfl
  · exact pqParty_file_ok _ _ (Nat.le_trans (partyAddress_text_len_le p) (by decide))
  · exact pqParty_file_ok _ _ (Nat.le_trans (Nat.le_of_lt (idKeyPair_encode_lt256 me.idPriv)) (by decide))
  · exact pqParty_file_ok _ _ (by
      have h4 : (CryptoVerification.SignalSession.le32 me.regId).length = 4 := rfl; omega)

theorem pqParty_in_domain_of_reachable (p : Party) (me : LocalIdentity) (peerId : IdentityKey)
    (x : RecordExtras) (g : GhostState Bytes)
    (hR : CryptoVerification.E2E.ReachablePqxdhSession realPEParams me x g)
    (hparty : g.party = p) :
    PqxdhPartyInSpecDomain realPEParams
      { party := p, me := me, peerId := some peerId, session := some (x, g),
        signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] } := by
  have hrec_le := reachPqFor_encodeRecord_le_1209331_of_eq
    (reachablePqxdhSessionFor_partyAddress_iff.mpr hR) rfl
  refine ⟨fun x' g' hEq => by
      simp only [Option.some.injEq, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩; exact ⟨⟨g, hR, rfl, rfl⟩, hparty, by omega⟩,
    fun f hf => ?_, List.nodup_nil, List.nodup_nil, List.nodup_nil, List.nodup_nil⟩
  simp only [encodeDir, List.map_nil, List.flatten_nil, List.append_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ((rfl | rfl | rfl) | rfl) | rfl
  · exact pqParty_base3_ok p me (Or.inl rfl)
  · exact pqParty_base3_ok p me (Or.inr (Or.inl rfl))
  · exact pqParty_base3_ok p me (Or.inr (Or.inr rfl))
  · exact pqParty_file_ok _ _ (by simp [IdentityKey.serialize, PublicKey.serialize])
  · exact pqParty_file_ok _ _ hrec_le

theorem pqParty_sessionless_in_domain (p : Party) (me : LocalIdentity) :
    PqxdhPartyInSpecDomain realPEParams
      { party := p, me := me, peerId := none, session := none,
        signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] } :=
  ⟨(fun _ _ h => nomatch h), (fun f hf => by
      simp only [encodeDir, List.map_nil, List.flatten_nil, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hf
      exact pqParty_base3_ok p me hf),
    List.nodup_nil, List.nodup_nil, List.nodup_nil, List.nodup_nil⟩

theorem pqParty_responder1_in_domain (p : Party) (me : LocalIdentity)
    (spkId : BitVec 32) (spk : PqSignedKey) (kpkId : BitVec 32) (kpk : PqKyberKey) :
    PqxdhPartyInSpecDomain realPEParams
      { party := p, me := me, peerId := none, session := none,
        signed := [(spkId, spk)], oneTime := [], kyberOneTime := [],
        kyberLastResort := [(kpkId, kpk, [])] } := by
  refine ⟨(fun _ _ h => nomatch h), (fun f hf => ?_),
    List.nodup_singleton _, List.nodup_nil, List.nodup_nil, List.nodup_singleton _⟩
  simp only [encodeDir, List.cons_append, List.nil_append, List.append_nil,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pqParty_base3_ok p me (Or.inl rfl)
  · exact pqParty_base3_ok p me (Or.inr (Or.inl rfl))
  · exact pqParty_base3_ok p me (Or.inr (Or.inr rfl))
  · exact pqParty_file_ok _ _ (Nat.le_trans (signedPreKeyRecord_encode_len_le spkId
      (djbKey (keyPairOf realPEParams.C spk.priv).publicKey.bytes) spk.priv.toList spk.sig.toList
      spk.timestamp (by simp [djbKey]) (by simp) (by simp)) (by decide))
  · exact pqParty_file_ok _ _ (Nat.le_trans (signedPreKeyRecord_encode_len_le kpkId
      (kyberKey kpk.pub) (0x08#8 :: kpk.sec.toList) kpk.sig.toList kpk.timestamp
      (by simp [kyberKey]) (by simp) (by simp)) (by decide))
  · exact pqParty_file_ok _ _ (by decide)

theorem session_encrypt_ok_local (C : Crypto)
    (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (spqr : CryptoGames.LibsignalSession.Spqr Bytes Bytes)
    (idA_key idB_key : IdentityKey) (spkPub : PublicKey)
    (ck0 : CryptoGames.Ratchet.ChainKey)
    (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
    (ephA : KeyPair) (sck : ChainKey)
    (stA_pq0 stA_pq1 : Bytes) (salt1 : CryptoGames.HKDF.Salt)
    (pqMsg1 m rSend : Bytes) (addrs : Option Bytes)
    (hsck : (sck.index == BitVec.allOnes 32) = false)
    (hSpqrSend : spqr.send stA_pq0 rSend = some (stA_pq1, salt1, pqMsg1))
    (hSpqrSendPan : spqr.sendPanics stA_pq0 rSend = false) :
    let sBase := (((SessionState.new currentVersion idA_key idB_key pA.1
      stA_pq0).addReceiverChain spkPub ⟨ck0, 0#32⟩).setSenderChain
      ephA sck).setUnacknowledgedPreKeyMessage
    let mk := (sck.messageKeys C.F).generateKeys C.F salt1
    let ctext := CryptoGames.LibsignalSession.aesCbcEncrypt C.E mk.cipherKey mk.iv m
    let msg := SignalMessage.new C.F codec currentVersion mk.macKey addrs
      ephA.publicKey sck.index 0#32 ctext idA_key idB_key pqMsg1
    let sNext := { (((SessionState.new currentVersion idA_key idB_key pA.1
      stA_pq0).addReceiverChain spkPub ⟨ck0, 0#32⟩).setSenderChain
      ephA ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac C.F sck.key CryptoGames.Ratchet.chainKeySeed),
        sck.index + 1#32⟩).setUnacknowledgedPreKeyMessage with pqRatchetState := stA_pq1 }
    SessionState.messageEncrypt C codec spqr addrs m rSend sBase = (.ok msg, sNext) := by
  intro sBase mk ctext msg sNext
  have hFrom : Mut.exec OutgoingTripleRatchet.fromSessionState sBase =
      (.ok ⟨ephA, sck, 0, stA_pq0, currentVersion, idA_key, idB_key⟩,
       { sBase with pqRatchetState := [] }) := rfl
  unfold SessionState.messageEncrypt; rw [hFrom]
  dsimp only [OutgoingTripleRatchet.encrypt, Mut.exec, ExceptT.run, StateT.run, Id.run,
    monadLift, MonadLift.monadLift, MonadLiftT.monadLift, liftM, ExceptT.lift, Functor.map,
    StateT.map, bind, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, Pure.pure,
    ExceptT.pure, StateT.bind, StateT.pure, get, getThe, MonadStateOf.get, StateT.get]
  simp only [hSpqrSendPan, Bool.false_eq_true, ↓reduceIte]
  rw [hSpqrSend]
  dsimp only [CryptoGames.LibsignalSession.liftE, ChainKey.nextChainKey,
    StateT.bind, ExceptT.bindCont, StateT.pure, set, MonadStateOf.set, StateT.set]
  have hsck_ne : sck.index ≠ BitVec.allOnes 32 := fun h => by
    rw [h, beq_self_eq_true] at hsck; cases hsck
  simp only [hsck_ne, ↓reduceIte]; rfl

theorem decodeIdentityKey_ofSession_remote (x : RecordExtras) (g : GhostState Bytes)
    (idB : IdentityKey) (hrem : g.session.remoteIdentity = some idB) :
    (ProtoSessionData.ofSession (pqSessionOf x g)).remoteIdentityPublic.isEmpty = false ∧
    LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
      (ProtoSessionData.ofSession (pqSessionOf x g)).remoteIdentityPublic = .ok idB := by
  dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem]
  refine ⟨by simp [IdentityKey.serialize, PublicKey.serialize], ?_⟩
  dsimp only [Option.map, Option.getD,
    LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey,
    IdentityKey.serialize, PublicKey.serialize, PublicKey.deserialize]
  simp only [CryptoGames.LibsignalSession.djbType, ne_eq, not_true_eq_false, ↓reduceIte,
    List.Vector.toList_length, le_refl, ↓reduceDIte, Except.map]
  exact congrArg Except.ok (congrArg IdentityKey.mk (congrArg PublicKey.mk
    (List.Vector.eq _ _ (by dsimp only [List.Vector.toList]; rw [List.take_of_length_le (by simp)]))))

theorem cmSerializedLen_preKey_le (xa : RecordExtras) (idA : IdentityKey) (sm : SignalMessage)
    (pt : List (BitVec 8)) (hpt : pt.length ≤ 1024)
    (hsm : sm.serialized.length ≤ pt.length + 512)
    (hkyb : ∀ ky, xa.kyber = some ky → ky.ciphertext.length = 1569) :
    let kybPay : Option CryptoGames.LibsignalSessionApi.KyberPayload :=
      xa.kyber.map fun k => ⟨k.preKeyId, k.ciphertext⟩
    let pksm := CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new currentVersion
      xa.localRegistrationId xa.pending.preKeyId xa.pending.signedPreKeyId
      kybPay xa.pending.baseKey idA sm
    cmSerializedLen (.preKey pksm sm.addresses) ≤ pt.length + 65536 := by
  intro kybPay pksm
  dsimp only [cmSerializedLen, pksm]
  unfold CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new
    CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode IdentityKey.serialize
  dsimp only; simp only [List.length_cons, List.length_append]
  have hu (t : Nat) (ht : 8 * t < 128) (o : Option (BitVec 32)) :
      (CryptoGames.LibsignalSessionApi.Prost.uint32Field t o).length ≤ 11 := by
    cases o with
    | none => simp [CryptoGames.LibsignalSessionApi.Prost.uint32Field]
    | some v =>
      unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
      rw [List.length_append, prostKey_len_one (by omega),
        prostVarint_eq_encodeVarint (by have := v.isLt; omega)]
      have := varintAux_len_le 10 (BitVec.ofNat 64 v.toNat)
      unfold CryptoVerification.LibsignalProtoCodec.encodeVarint; omega
  have hb33 (t : Nat) (ht : 8 * t + 2 < 128) (pk : PublicKey) :
      (CryptoGames.LibsignalSessionApi.Prost.bytesField t (some pk.serialize)).length ≤ 45 := by
    unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
    rw [List.length_append, List.length_append, prostKey_len_one ht,
      show pk.serialize.length = 33 by simp [PublicKey.serialize], prostVarint_len_one (by omega)]
    omega
  have hf4 : (CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some sm.serialized)).length ≤
      sm.serialized.length + 11 := by
    unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
    rw [List.length_append, List.length_append, prostKey_len_one (by omega),
      prostVarint_eq_encodeVarint (by omega)]
    have := varintAux_len_le 10 (BitVec.ofNat 64 sm.serialized.length)
    unfold CryptoVerification.LibsignalProtoCodec.encodeVarint; omega
  have hf78 : (CryptoGames.LibsignalSessionApi.Prost.uint32Field 7 (kybPay.map (·.preKeyId))).length +
      (CryptoGames.LibsignalSessionApi.Prost.bytesField 8 (kybPay.map (·.ciphertext))).length ≤ 1600 := by
    dsimp only [kybPay]
    cases hxk : xa.kyber with
    | none => simp [CryptoGames.LibsignalSessionApi.Prost.uint32Field,
        CryptoGames.LibsignalSessionApi.Prost.bytesField]
    | some ky =>
      dsimp only [Option.map]
      have := hu 7 (by omega) (some ky.preKeyId)
      unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
      rw [List.length_append, List.length_append, prostKey_len_one (by omega),
        hkyb ky hxk, prostVarint_eq_encodeVarint (by decide),
        show (CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 1569)).length = 2 from rfl]
      omega
  have := hu 1 (by omega) xa.pending.preKeyId
  have := hb33 2 (by omega) xa.pending.baseKey
  have := hb33 3 (by omega) idA.publicKey
  have := hu 5 (by omega) (some xa.localRegistrationId)
  have := hu 6 (by omega) (some xa.pending.signedPreKeyId)
  omega

theorem encodeBytesField_length_le (tag : Nat) (bs : List (BitVec 8)) :
    (CryptoVerification.LibsignalProtoCodec.encodeBytesField tag (some bs)).length ≤
      bs.length + 20 := by
  unfold CryptoVerification.LibsignalProtoCodec.encodeBytesField
    CryptoVerification.LibsignalProtoCodec.encodeKey
    CryptoVerification.LibsignalProtoCodec.WireType.toNat
  have := CryptoVerification.E2E.encodeVarint_length_le (BitVec.ofNat 64 (tag * 8 + 2))
  have := CryptoVerification.E2E.encodeVarint_length_le (BitVec.ofNat 64 bs.length)
  simp only [List.length_append]; omega

theorem encodeUint32Field_length_le (tag : Nat) (v : BitVec 32) :
    (CryptoVerification.LibsignalProtoCodec.encodeUint32Field tag (some v)).length ≤ 20 := by
  unfold CryptoVerification.LibsignalProtoCodec.encodeUint32Field
    CryptoVerification.LibsignalProtoCodec.encodeKey
    CryptoVerification.LibsignalProtoCodec.WireType.toNat
  have := CryptoVerification.E2E.encodeVarint_length_le (BitVec.ofNat 64 (tag * 8))
  have := CryptoVerification.E2E.encodeVarint_length_le (v.zeroExtend 64)
  simp only [List.length_append, Nat.add_zero]; omega

theorem preKeyMessageFields_bytes_length_le (m : PreKeyMessageFields)
    (hin : m.inner.length + 2048 < 2 ^ 32) :
    m.bytes.length ≤ m.inner.length + 2048 := by
  have hdjb (t : Nat) (ht : 8 * t + 2 < 128) (v : List.Vector (BitVec 8) 32) :
      (CryptoGames.LibsignalSessionApi.Prost.bytesField t (some (djbKey v))).length ≤ 53 := by
    unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
    rw [List.length_append, List.length_append, prostKey_len_one ht,
      show (djbKey v).length = 33 by simp [djbKey], prostVarint_len_one (by omega)]
    omega
  have hu32 (t : Nat) (ht : 8 * t < 128) (o : Option (BitVec 32)) :
      (CryptoGames.LibsignalSessionApi.Prost.uint32Field t o).length ≤ 11 := by
    cases o with
    | none => simp [CryptoGames.LibsignalSessionApi.Prost.uint32Field]
    | some v =>
      unfold CryptoGames.LibsignalSessionApi.Prost.uint32Field
      rw [List.length_append, prostKey_len_one (by omega),
        prostVarint_eq_encodeVarint (by have := v.isLt; omega)]
      have := CryptoVerification.E2E.encodeVarint_length_le (BitVec.ofNat 64 v.toNat)
      omega
  have h4 : (CryptoGames.LibsignalSessionApi.Prost.bytesField 4 (some m.inner)).length ≤
      m.inner.length + 11 := by
    unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
    rw [List.length_append, List.length_append, prostKey_len_one (by omega),
      prostVarint_eq_encodeVarint (by omega)]
    have := CryptoVerification.E2E.encodeVarint_length_le (BitVec.ofNat 64 m.inner.length)
    omega
  have h8 : (CryptoGames.LibsignalSessionApi.Prost.bytesField 8
      (some (CryptoVerification.E2E.kyberKey m.kyberCt))).length ≤ 1580 := by
    unfold CryptoGames.LibsignalSessionApi.Prost.bytesField
    rw [List.length_append, List.length_append, prostKey_len_one (by omega),
      show (CryptoVerification.E2E.kyberKey m.kyberCt).length = 1569 by
        rw [CryptoVerification.E2E.kyberKey, List.length_cons, List.Vector.toList_length],
      prostVarint_eq_encodeVarint (by decide),
      show (CryptoVerification.LibsignalProtoCodec.encodeVarint
        (BitVec.ofNat 64 1569)).length = 2 from rfl]
    omega
  have := hu32 1 (by omega) m.opkId; have := hdjb 2 (by omega) m.baseKey
  have := hdjb 3 (by omega) m.idPub; have := hu32 5 (by omega) (some m.regId)
  have := hu32 6 (by omega) (some m.spkId); have := hu32 7 (by omega) (some m.kpkId)
  unfold PreKeyMessageFields.bytes CryptoGames.LibsignalSessionApi.ProtoPreKeySignalMessage.encode
  simp only [List.length_cons, List.length_append]; omega

theorem computeMac_length_8 (F : ShaCompress) (idS idR : IdentityKey) (k : BitVec 256)
    (msg : List (BitVec 8)) : (computeMac F idS idR k msg).length = 8 :=
  CryptoGames.LibsignalSM.Proofs.Correctness.computeMac_length F idS idR k msg

/-! ### `Mut.exec` Stepping Lemmas -/

theorem mut_exec_bind {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (s : σ) :
    Mut.exec (m >>= f) s = match Mut.exec m s with
      | (.ok a, s') => Mut.exec (f a) s' | (.error e, s') => (.error e, s') := by
  unfold Mut.exec; simp only [ExceptT.run_bind, StateT.run_bind]
  rcases (m.run).run s with ⟨r, s'⟩; cases r <;> rfl

theorem mut_exec_pure {σ α : Type} (a : α) (s : σ) : Mut.exec (pure a : Mut σ α) s = (.ok a, s) := rfl
theorem mut_exec_throw {σ α : Type} (e : SignalProtocolError) (s : σ) :
    Mut.exec (throw e : Mut σ α) s = (.error e, s) := rfl
theorem mut_exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) :
    Mut.exec (CryptoGames.LibsignalSession.liftE r : Mut σ α) s = (r, s) := by cases r <;> rfl
theorem mut_exec_get {σ : Type} (s : σ) : Mut.exec (get : Mut σ σ) s = (.ok s, s) := rfl
theorem mut_exec_set {σ : Type} (s' s : σ) : Mut.exec (set s' : Mut σ Unit) s = (.ok (), s') := rfl
theorem mut_exec_modify {σ : Type} (f : σ → σ) (s : σ) :
    Mut.exec (modify f : Mut σ Unit) s = (.ok (), f s) := rfl

theorem mut_exec_fromSessionState {PQ : Type} [Inhabited PQ] (s : SessionState PQ) :
    Mut.exec TripleRatchet.fromSessionState s =
      match s.remoteIdentity with
      | none =>
        (.error (.invalidSessionStructure .missingRemoteIdentity),
          { s with receiverChains := [], pqRatchetState := default })
      | some remote =>
        (.ok ⟨⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter,
              CryptoGames.LibsignalSession.maxForwardJumps⟩,
            s.pqRatchetState, s.localIdentity, remote⟩,
          { s with receiverChains := [], pqRatchetState := default }) := by
  unfold TripleRatchet.fromSessionState; simp only [mut_exec_bind, mut_exec_get]
  have h1 : Mut.exec SessionState.takeRatchetState s =
      (.ok ⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter,
          CryptoGames.LibsignalSession.maxForwardJumps⟩, { s with receiverChains := [] }) := rfl
  have h2 (s' : SessionState PQ) : Mut.exec SessionState.takePqRatchetState s' =
      (.ok s'.pqRatchetState, { s' with pqRatchetState := default }) := rfl
  rw [h1]; dsimp only; rw [h2]; dsimp only; cases s.remoteIdentity <;> rfl

theorem mut_exec_onRatchet {PQ α : Type} (m : Mut RatchetState α) (t : TripleRatchet PQ) :
    Mut.exec (TripleRatchet.onRatchet m) t = match Mut.exec m t.ratchet with
      | (.ok a, r') => (.ok a, { t with ratchet := r' })
      | (.error e, r') => (.error e, { t with ratchet := r' }) := by
  unfold TripleRatchet.onRatchet CryptoGames.LibsignalSession.zoom
  simp only [mut_exec_bind, mut_exec_get, mut_exec_set, mut_exec_liftE]
  rcases Mut.exec m t.ratchet with ⟨res, r'⟩; cases res <;> rfl

theorem mut_exec_ensure0 (C : Crypto) (pk : PublicKey) (ck0 : BitVec 256)
    (rk : CryptoGames.Ratchet.RootKey) (sc : Option CryptoGames.LibsignalSession.SenderChain)
    (pc : BitVec 32) (coins : BitVec 256) :
    Mut.exec (RatchetState.ensureReceiverChain C pk coins)
      ⟨rk, sc, [⟨pk, some ⟨ck0, 0#32⟩, []⟩], pc, CryptoGames.LibsignalSession.maxForwardJumps⟩ =
    (.ok ⟨ck0, 0#32⟩,
      ⟨rk, sc, [⟨pk, some ⟨ck0, 0#32⟩, []⟩], pc, CryptoGames.LibsignalSession.maxForwardJumps⟩) := by
  unfold RatchetState.ensureReceiverChain RatchetState.findReceiverChainKey
    RatchetState.findReceiverChainIndex
  simp only [mut_exec_bind, mut_exec_get, mut_exec_liftE, mut_exec_pure,
    List.findIdx?, List.findIdx?.go, beq_self_eq_true, ↓reduceIte, List.getElem?_cons_zero]

theorem mut_exec_consume0 (F : ShaCompress) (pk : PublicKey) (ck0 : BitVec 256)
    (rk : CryptoGames.Ratchet.RootKey) (sc : Option CryptoGames.LibsignalSession.SenderChain)
    (pc : BitVec 32) (mt : MessageType) :
    Mut.exec (RatchetState.consumeMessageKey F pk ⟨ck0, 0#32⟩ 0#32 mt)
      ⟨rk, sc, [⟨pk, some ⟨ck0, 0#32⟩, []⟩], pc, CryptoGames.LibsignalSession.maxForwardJumps⟩ =
    (.ok (ChainKey.messageKeys F ⟨ck0, 0#32⟩),
      ⟨rk, sc, [⟨pk, some ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac F ck0
        CryptoGames.Ratchet.chainKeySeed), 1#32⟩, []⟩], pc,
        CryptoGames.LibsignalSession.maxForwardJumps⟩) := by
  unfold RatchetState.consumeMessageKey RatchetState.setReceiverChainKey
    RatchetState.findReceiverChainIndex ChainKey.nextChainKey
  simp only [mut_exec_bind, mut_exec_get, mut_exec_set, mut_exec_pure, mut_exec_liftE,
    show ¬ ((0#32 : BitVec 32) < 0#32) from by decide,
    show ((0#32 : BitVec 32) - 0#32).toNat = 0 from rfl,
    show ¬ (CryptoGames.LibsignalSession.maxForwardJumps < 0) from by decide,
    show ¬ ((0#32 : BitVec 32) = BitVec.allOnes 32) from by decide,
    RatchetState.advanceChain, List.findIdx?, List.findIdx?.go, beq_self_eq_true, ↓reduceIte,
    List.getElem?_cons_zero, List.set_cons_zero]
  rfl

/-! ## 4. Standard Post-`init` Initiator Witness & Refutation Carriers -/

@[expose] def stdMeA : LocalIdentity := { idPriv := clampScalar (List.Vector.replicate 32 1#8), regId := 1#32 }
@[expose] def stdMeB : LocalIdentity := { idPriv := clampScalar (List.Vector.replicate 32 2#8), regId := 2#32 }
@[expose] def stdKlrPub : List.Vector (BitVec 8) 1568 := List.Vector.replicate 1568 0#8
@[expose] def stdKlrSec : List.Vector (BitVec 8) 3168 := List.Vector.replicate 3168 0#8
@[expose] def stdSpkPriv : List.Vector (BitVec 8) 32 := clampScalar (List.Vector.replicate 32 3#8)
@[expose] def stdKB : ResponderPreKeySecrets :=
  { spkId := 1#32, spkPriv := stdSpkPriv, kpkId := 1#32, kpkPub := stdKlrPub, kpkSec := stdKlrSec, opk := none }
@[expose] def stdTInit : List.Vector (BitVec 8) initiateTapeLen := List.Vector.replicate initiateTapeLen 0#8
@[expose] noncomputable def stdX : UnreachedPqxdhPrimitives :=
  realUnreachedPrims (fun _ => (List.replicate 1568 0, List.replicate 3168 0))
noncomputable def stdSpkSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec stdMeB.idPriv
    (djbKey (keyPairOf realPEParams.C stdSpkPriv).publicKey.bytes) (List.Vector.replicate 64 0#8)
noncomputable def stdKlrSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec stdMeB.idPriv (kyberKey stdKlrPub) (List.Vector.replicate 64 0#8)
noncomputable def stdBundleB : PreKeyBundleFields :=
  honestBundle realPEParams.C stdMeB stdKB stdSpkSig stdKlrSig

private theorem std_initiateState_some :
    ∃ (xA : RecordExtras) (gA : GhostState Bytes)
      (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (ck0 pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState stdX realPEParams .A stdMeA stdBundleB stdTInit = some (xA, gA) ∧
      gA.party = .A ∧ gA.epoch = 0 ∧
      gA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf realPEParams.C stdMeA.idPriv).publicKey⟩
            ⟨⟨stdBundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨stdBundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage :=
  initiateState_some_real stdMeA stdMeB stdKB stdTInit rfl

noncomputable def stdXA : RecordExtras := Classical.choose std_initiateState_some
noncomputable def stdGA : GhostState Bytes := Classical.choose (Classical.choose_spec std_initiateState_some)

theorem std_init_spec :
    ∃ (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (ck0 pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState stdX realPEParams .A stdMeA stdBundleB stdTInit = some (stdXA, stdGA) ∧
      stdGA.party = .A ∧ stdGA.epoch = 0 ∧
      stdGA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf realPEParams.C stdMeA.idPriv).publicKey⟩
            ⟨⟨stdBundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨stdBundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage :=
  Classical.choose_spec (Classical.choose_spec std_initiateState_some)

@[expose] noncomputable def stdStA1 : PqParty :=
  { party := .A, me := stdMeA, peerId := some ⟨⟨stdBundleB.idPub⟩⟩,
    session := some (stdXA, stdGA),
    signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] }

theorem std_stA1_in_domain : PqxdhPartyInSpecDomain realPEParams stdStA1 := by
  obtain ⟨_, _, _, _, hinit, hparty, _, _⟩ := std_init_spec
  exact pqParty_in_domain_of_reachable .A stdMeA ⟨⟨stdBundleB.idPub⟩⟩ stdXA stdGA
    (.initiate stdX .A stdMeA stdBundleB stdTInit stdXA stdGA hinit) hparty

@[expose] def dummyUnreachedPrims : UnreachedPqxdhPrimitives :=
  { sigPkGen := fun _ => [], sigSign := fun _ _ _ => [], scalarMul := fun _ _ => [],
    scalarAdd := fun _ _ => [], kemKeyGen := fun _ => ([], []), pow8 := fun _ => [],
    isValidDhTriple := fun _ _ _ => false }

theorem binaryRefinementRefuted_of_recv_whisper_ne {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (c : List (BitVec 8)) (hcCap : (wireWhisper :: c).length ≤ stdinCapBytes)
    (rc : BitVec 256) {o : Outcome}
    (hRun : cliRun elf (pqRecvInputs realPEParams st (wireWhisper :: c) rc) = some o)
    (hNe : o ≠ pqxdhExpectedOutcome realPEParams
      (pqRecvInputs realPEParams st (wireWhisper :: c) rc)
      (pqRecvWhisperModel realPEParams st c rc)) :
    BinaryRefinementRefuted bytes :=
  BugInjection.Proofs.Computational.Tier1b.RoundtripRefute.binaryRefinementRefuted_of_recvWhisper_ne
    hParse st hDom c hcCap rc hRun hNe

theorem binaryRefinementRefuted_of_recv_whisper_unmatched {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (c : List (BitVec 8)) (hcLen : c.length < 2 ^ 32) (rc : BitVec 256)
    (hNone : cliRun elf (pqRecvInputs realPEParams st (wireWhisper :: c) rc) = none)
    (hNoStuck : ¬ CliReachesSampleNttStuck elf
      (pqRecvInputs realPEParams st (wireWhisper :: c) rc)) :
    BinaryRefinementRefuted bytes := by
  refine binaryRefinementRefuted_of_not_correct hParse fun hCorr => ?_
  rcases ((hCorr dummyUnreachedPrims).1 st hDom).2.2.1 c rc hcLen with ⟨_, hSome, _⟩ | ⟨_, hStuck⟩
  · rw [hNone] at hSome; cases hSome
  · exact hNoStuck hStuck

theorem binaryRefinementRefuted_of_recv_prekey_ne {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (m : PreKeyMessageFields) (hmIn : m.inner.length + 2048 < 2 ^ 32)
    (hMatch : ∀ x g, st.session = some (x, g) →
      CryptoVerification.SignalSession.PqSessionMatches x g m)
    (hmCap : (wirePrekey :: m.bytes).length ≤ stdinCapBytes)
    (rc : BitVec 256) {o : Outcome}
    (hRun : cliRun elf (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc) = some o)
    (hNe : ∀ X : UnreachedPqxdhPrimitives,
      o ≠ pqxdhExpectedOutcome realPEParams
        (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc)
        (pqRecvPrekeyModel X realPEParams st m rc)) :
    BinaryRefinementRefuted bytes := by
  refine binaryRefinementRefuted_of_not_correct hParse fun hCorr => ?_
  rcases ((hCorr dummyUnreachedPrims).1 st hDom).2.2.2.1 m rc hmIn hMatch with
    ⟨o', hRun', hEq'⟩ | ⟨hNone, _⟩
  · have hOeq : o' = o := Option.some.inj (hRun'.symm.trans hRun); subst hOeq
    simp only [Nat.not_lt.mpr hmCap, ↓reduceIte] at hEq'; exact hNe dummyUnreachedPrims hEq'
  · rw [hRun] at hNone; cases hNone

/-! ## 5. Shared SHAKE-128 Block Certs, Session-Record Injectivity, & CLI Eval Bridges -/

/-- Decidable `nBlocks`-block SHAKE-128 rejection-sampling termination check. -/
@[expose] def checkBlocksTerm (nBlocks : Nat) (seed34 : List (BitVec 8)) : Bool :=
  let s0 := keccakAbsorbFast 21 0x1f#8 seed34
  let bs := keccakSqueezeBlocksFast 21 nBlocks s0
  decide (256 ≤ (parseRej12CandidatesFast bs).length)

/-- Fast array-backed `parseRej12CandidatesFast` agrees with pure `parseRej12Candidates`. -/
theorem parseRej12CandidatesFast_eq (bs : List (BitVec 8)) :
    parseRej12CandidatesFast bs = CryptoGames.MLKEM.parseRej12Candidates bs := by
  unfold CryptoGames.MLKEM.parseRej12Candidates
  have hsz : bs.toArray.size = bs.length := rfl
  have hg (i : Nat) : bs.toArray.getD i 0#8 = bs.getD i 0#8 :=
    (arrayGetDFast_eq bs.toArray i 0#8).symm
  simp only [hsz, hg]
  suffices ∀ n (xs : List (BitVec 8)), xs.length = n →
      parseRej12CandidatesFast xs =
        ((List.range (xs.length / 3)).map fun t =>
          let b0 := (xs.getD (3 * t) 0#8).toNat
          let b1 := (xs.getD (3 * t + 1) 0#8).toNat
          let b2 := (xs.getD (3 * t + 2) 0#8).toNat
          let d1 := b0 + 256 * (b1 % 16)
          let d2 := (b1 / 16) + 16 * b2
          (if d1 < CryptoGames.MLKEM.mlkemQ then [d1] else []) ++
            (if d2 < CryptoGames.MLKEM.mlkemQ then [d2] else [])).flatten from
    this bs.length bs rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs hlen
    rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
    · simp [parseRej12CandidatesFast]
    · simp [parseRej12CandidatesFast]
    · simp [parseRej12CandidatesFast]
    · have hdiv : (b0 :: b1 :: b2 :: rest).length / 3 = rest.length / 3 + 1 := by simp; omega
      simp only [parseRej12CandidatesFast, hdiv, List.range_succ_eq_map, List.map_cons,
        List.flatten_cons, List.map_map, List.append_assoc]
      congr 2; rw [ih rest.length (by simp at hlen; omega) rest rfl]; congr 1

/-- Soundness of `checkBlocksTerm nBlocks` (`3 ≤ nBlocks`) for `Shake128SeedTerminates`. -/
theorem checkBlocksTerm_sound {nBlocks : Nat} {seed34 : List (BitVec 8)}
    (hn : 3 ≤ nBlocks) (h : checkBlocksTerm nBlocks seed34 = true) :
    CryptoGames.MLKEM.Shake128SeedTerminates seed34 := by
  unfold checkBlocksTerm at h
  rw [decide_eq_true_eq, parseRej12CandidatesFast_eq] at h
  have hsq : keccakSqueezeBlocksFast 21 nBlocks (keccakAbsorbFast 21 0x1f#8 seed34) =
      CryptoGames.MLKEM.shake128FirstBlocks seed34 nBlocks := by
    unfold CryptoGames.MLKEM.shake128FirstBlocks
    rw [← keccakAbsorbFast_eq, ← keccakSqueezeBlocksFast_eq 21 nBlocks]
  rw [hsq] at h
  exact ⟨nBlocks - 3, by rwa [show nBlocks - 3 + 3 = nBlocks by omega]⟩

private theorem sessionDataDeserBounded_of_bounded {sd : ProtoSessionData}
    (hb : SessionDataBounded sd) : SessionDataDeserBounded sd := by
  rcases hb with ⟨_, _, _, hpq, hl1, hl2, hl3, hl4, hrc5, hrcs, hsc, hpp, hpk⟩
  refine ⟨hl1, hl2, hl3, hl4, by omega, hpp, hpk, by omega, fun ch hch => ?_⟩
  rcases hch with hmem | hsnd
  · obtain ⟨c1, c2, c3, c4, c5⟩ := hrcs ch hmem
    refine ⟨c1, c2, c3, c4, fun mk hmk => ?_⟩
    obtain ⟨e1, e2, e3, h4⟩ := c5 mk hmk
    exact ⟨by simp [e1], by simp [e2], by simp [e3], h4⟩
  · obtain ⟨c1, c2, c3, cmks⟩ := hsc ch hsnd
    exact ⟨c1, c2, c3, by simp [cmks], fun _ hm => by rw [cmks] at hm; cases hm⟩

/-- Injectivity of `encodeRecordStructure [] (some sd)` on `SessionDataBounded` sessions. -/
theorem encodeRecordStructure_inj_nil {sd1 sd2 : ProtoSessionData}
    (h1 : SessionDataBounded sd1) (h2 : SessionDataBounded sd2)
    (heq : encodeRecordStructure [] (some sd1) = encodeRecordStructure [] (some sd2)) :
    sd1 = sd2 := by
  have htail : CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
        (BitVec.ofNat 64 (encodeSessionStructure sd1).length) ++ encodeSessionStructure sd1 =
      CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
        (BitVec.ofNat 64 (encodeSessionStructure sd2).length) ++ encodeSessionStructure sd2 := by
    simpa [encodeRecordStructure, encodePrevSessions, encodeDelimited] using heq
  have hdv := congrArg CryptoVerification.LibsignalProtoCodec.decodeVarint htail
  rw [decodeVarint_spqr, decodeVarint_spqr] at hdv
  have hes : encodeSessionStructure sd1 = encodeSessionStructure sd2 :=
    (Prod.mk.inj (Option.some.inj hdv)).2
  have hd1 := (encodeSessionStructure_step (sessionDataDeserBounded_of_bounded h1) []
    ((encodeSessionStructure sd1).length + 1) (Nat.lt_succ_self _)).1
  have hd2 := (encodeSessionStructure_step (sessionDataDeserBounded_of_bounded h2) []
    ((encodeSessionStructure sd2).length + 1) (Nat.lt_succ_self _)).1
  rw [List.append_nil] at hd1 hd2; rw [hes] at hd1
  exact (Prod.mk.inj (Option.some.inj (hd1.symm.trans hd2))).1

/-- Generic `handshakeProcessPrekeyEval` step for a session-free single-key responder (`spkId = kpkId = 1`). -/
theorem handshakeProcessPrekeyEval_responder1
    (pops : CliProtocolModelOps) (stB : PqParty) (hdom : PqxdhPartyInSpecDomain realPEParams stB)
    (meB : LocalIdentity) (spkPriv : List.Vector (BitVec 8) 32)
    (kpkPub : List.Vector (BitVec 8) 1568) (kpkSec : List.Vector (BitVec 8) 3168)
    (idB spkB : KeyPair) (ctBs : List (BitVec 8)) (rc : BitVec 256) (stdin : List (BitVec 8))
    (pm : CryptoGames.LibsignalSessionApi.PreKeySignalMessage) (bobSd0 bobSd : ProtoSessionData)
    (hstB : stB =
      { party := .B, me := meB, peerId := none, session := none,
        signed := [(1#32, ⟨spkPriv, List.Vector.replicate 64 0#8, 0#64⟩)],
        oneTime := [], kyberOneTime := [],
        kyberLastResort := [(1#32, ⟨kpkPub, kpkSec, List.Vector.replicate 64 0#8, 0#64⟩, [])] })
    (hidB : keyPairOf realPEParams.C meB.idPriv = idB)
    (hspkB : keyPairOf realPEParams.C spkPriv = spkB)
    (hpm_match : pops.promoteMatch [] none pm.messageVersion.toNat pm.baseKey.serialize =
      some (false, [], none))
    (hpm_prev : pops.promotePrev [] none = [])
    (hpm_ver : pm.messageVersion = 4#8) (hpm_spk : pm.signedPreKeyId = 1#32)
    (hpm_kpk : pm.kyberPayload = some ⟨1#32, ctBs⟩) (hpm_opk : pm.preKeyId = none)
    (hbob : pops.bobEval ⟨idB.publicKey⟩ idB.privateKey spkB pm.identityKey pm.baseKey
      kpkPub.toList kpkSec.toList ctBs none false spkB = .ok bobSd0)
    (hsd : { bobSd0 with remoteRegistrationId := pm.registrationId, localRegistrationId := meB.regId } = bobSd) :
    let entries := (Arm64.Process.initFsState (CryptoVerification.SignalSession.cliProcessInputs
      (pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B) stB stdin rc))).entries
    handshakeProcessPrekeyEval pops entries pm
      (bytesOfString (partyAddress .A).name) (bytesOfString (partyAddress .B).name)
      [] [] [] [] [] [] none = some ([], bobSd, some (1#32, 1#32), none) := by
  intro entries
  have hpair := validAddressPair_partyAddress
  have hdomFor := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  have hstores := storesEval_pqInputsFor hpair hdomFor (cmd := .recv (partyAddress .A)) (extra := [])
    (coins := keyToBytes32 rc) (stdin := stdin) (by intro _ h; cases h) (by intro _ h; cases h)
  have hst_p : stB.party = .B := by rw [hstB]
  have hst_other : addrOfParty (partyAddress .A) (partyAddress .B) stB.party.other = partyAddress .A := by
    rw [hst_p]; rfl
  have hent_eq : entries = (Arm64.Process.initFsState (CryptoVerification.SignalSession.cliProcessInputs
      (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) stB (.recv (partyAddress .A)) []
        (keyToBytes32 rc) stdin))).entries := by
    dsimp only [entries, pqRecvInputsFor]; rw [hst_other]
  have hpeer : evalPeerIdentity entries [] (bytesOfString (partyAddress .A).name) = some none := by
    have h := hstores.2.2.2.1; rw [hst_other] at h; rw [hent_eq, h, show stB.peerId = none by rw [hstB]]
  have hspk : evalGetSignedPreKey entries [] 1#32 =
      some ({ id := 1#32, publicKey := djbKey spkB.publicKey.bytes, privateKey := spkPriv.toList,
              signature := (List.Vector.replicate 64 0#8).toList, timestamp := 0#64 }) := by
    have h := hstores.2.2.2.2.1 1#32
    rw [hent_eq, h, show stB.signed = [(1#32, ⟨spkPriv, List.Vector.replicate 64 0#8, 0#64⟩)] by rw [hstB]]
    dsimp only [List.lookup, Option.map]; rw [beq_self_eq_true]; dsimp only; rw [hspkB]
  have hspk_dec : curveKeyPairDecode (djbKey spkB.publicKey.bytes) spkPriv.toList = .ok spkB := by
    unfold curveKeyPairDecode; rw [deserialize_djbKey]
    have hl : spkPriv.toList.length = 32 := List.Vector.toList_length _
    simp only [hl, ↓reduceDIte, Except.ok.injEq]
    rw [← hspkB]; unfold keyPairOf; dsimp only
    apply congrArg (KeyPair.mk _); apply congrArg CryptoGames.LibsignalSession.PrivateKey.mk
    apply List.Vector.eq
    exact (LibsignalBinary.Proofs.Cli.HandshakeInitiate0.clampScalar_toList_eq hl).symm
  have hkpk : evalGetKyberPreKey entries [] [] 1#32 =
      some ({ id := 1#32, publicKey := kyberKey kpkPub, privateKey := 0x08#8 :: kpkSec.toList,
              signature := (List.Vector.replicate 64 0#8).toList, timestamp := 0#64 }) := by
    have h := hstores.2.2.2.2.2.2 1#32
    rw [hent_eq, h, show stB.kyberOneTime = [] by rw [hstB],
      show stB.kyberLastResort = [(1#32, ⟨kpkPub, kpkSec, List.Vector.replicate 64 0#8, 0#64⟩, [])] by rw [hstB]]
    simp [List.lookup]
  have hkem : kemKeyPairOpt (kyberKey kpkPub) (0x08#8 :: kpkSec.toList) = some (kpkPub.toList, kpkSec.toList) := by
    unfold kemKeyPairOpt kyberKey; simp [List.Vector.toList_length]
  have hid : evalGetIdentityKeyPair entries [] = some (⟨idB.publicKey⟩, idB.privateKey) := by
    have h := hstores.2.1; rw [hent_eq, h, show stB.me = meB by rw [hstB], hidB]
  have hreg : evalGetLocalRegId entries [] = some meB.regId := by
    have h := hstores.2.2.1; rw [hent_eq, h, show stB.me = meB by rw [hstB]]
  have hself : isSameAccountBool ⟨idB.publicKey⟩ (bytesOfString (partyAddress .B).name)
      pm.identityKey (bytesOfString (partyAddress .A).name) = false :=
    isSameAccountBool_validPair hpair .B ⟨idB.publicKey⟩ pm.identityKey
  unfold handshakeProcessPrekeyEval
  rw [hpeer]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hpm_match]; dsimp only
  rw [hpm_ver]; simp only [show ((4#8 : BitVec 8) == 3#8) = false by decide, Bool.false_eq_true, ↓reduceIte]
  rw [hpm_spk, hspk]; dsimp only; rw [hspk_dec]; dsimp only; rw [hpm_kpk]; dsimp only
  rw [hkpk]; dsimp only; rw [hkem]; dsimp only; rw [hpm_opk]; dsimp only
  rw [hid]; dsimp only; rw [hself, hbob]; dsimp only; rw [hreg]; dsimp only; rw [hpm_prev, hsd]

/-- Shared `ratchetEncFullDom` + `ratchetEncEval` + `CommitStoresValid` + `cliExecPre`/`cliExecEval`
bridge for `Cmd.send (partyAddress .B)` from any reachable Alice state with `pendingPreKey = true`. -/
theorem ratchetEnc_send_reachable_ok
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps)
    (stA : PqParty) (meA : LocalIdentity) (idA idB : IdentityKey)
    (x : RecordExtras) (g : GhostState Bytes)
    (pt : List (BitVec 8)) (coins : List.Vector (BitVec 8) 64)
    (otr0 otr1 : OutgoingTripleRatchet Bytes)
    (smFn : Option Bytes → SignalMessage) (sA' : SessionState Bytes) (ep' : Nat)
    (hstA : stA =
      { party := .A, me := meA, peerId := some idB, session := some (x, g),
        signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] })
    (hdom : PqxdhPartyInSpecDomain realPEParams stA)
    (hR : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B) meA x g)
    (hR' : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B) meA x
      { g with session := sA', epoch := ep' })
    (hpt_len : pt.length ≤ 1)
    (hpend : g.session.pendingPreKey = true) (hrem : g.session.remoteIdentity = some idB)
    (hver1 : otr1.sessionVersion = currentVersion) (hid1 : otr1.localIdentityKey = idA)
    (hidx0 : (otr0.senderChainKey.index == BitVec.allOnes 32) = false)
    (hpops_unack : pops.unackEval = cliProtocolOps.unackEval)
    (hpops_pksm : pops.pksmBuild = cliProtocolOps.pksmBuild)
    (hpops_after : pops.otrSessionAfter = cliProtocolOps.otrSessionAfter)
    (hsops_dec : sops.sessDec = sessDec) (hsops_enc : sops.sessEnc = sessEnc)
    (hsops_deser : sops.sessDeserBounded = LibsignalBinary.Proofs.Cli.LinkBudgets.cliStoresSpqrOps.sessDeserBounded)
    (hsops_ser : sops.sessSerBounded = PoolSerializeBounded)
    (hsops_pqr : sops.otrPqrValid = LibsignalBinary.Proofs.Cli.LinkBudgets.cliStoresSpqrOps.otrPqrValid)
    (hhops : ∃ stk, hops = defaultHrmModelOps pops sops stk)
    (hotr_eq : pops.otrExtract (.ofSession (pqSessionOf x g)) = .ok otr0)
    (hpqr_eq : otr0.pqrState = g.session.pqRatchetState)
    (hotr_eval : ∀ serAddrs,
      sops.otrEncryptEval realCrypto.F realPqxdhPrims.K otr0 pt serAddrs (coinsTapePad coins.toList) =
        .ok (smFn serAddrs, otr1))
    (hsm_len : ∀ serAddrs, (∀ bs, serAddrs = some bs → bs.length ≤ 64) →
      (smFn serAddrs).serialized.length ≤ pt.length + 512)
    (hpan : CryptoVerification.LibsignalSpqrV1.sendPanicsB
      (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      otr0.pqrState (coinsTapePad coins.toList) = false)
    (hsend_pre : ∀ sa, sops.otrSendPre otr0 pt sa (coinsTapePad coins.toList))
    (hterm : pops.allowSampleNttExcuse ∨
      sops.spqrSendTerminates otr0.pqrState (coinsTapePad coins.toList))
    (hnew_le : otr1.pqrState.length ≤ 286196)
    (hga_eq : applyOtrProto otr1 (.ofSession (pqSessionOf x g)) =
      .ofSession (pqSessionOf x { g with session := sA' })) :
    let inp := CryptoVerification.SignalSession.pqSendInputs realPEParams stA pt coins
    let fs0 := Arm64.Process.initFsState (CryptoVerification.SignalSession.cliProcessInputs inp)
    let cmd := CryptoVerification.SignalSession.Cmd.send (partyAddress .B)
    let rName := bytesOfString (partyAddress .B).name
    let rDev := BitVec.ofNat 8 (partyAddress .B).device
    let serAddrsAB := serializeAddresses (partyAddress .A) (partyAddress .B)
    let sm := smFn (some serAddrsAB)
    let pksm := CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new currentVersion
      x.localRegistrationId x.pending.preKeyId x.pending.signedPreKeyId
      (x.kyber.map fun k => ⟨k.preKeyId, k.ciphertext⟩) x.pending.baseKey idA sm
    let st' : StoresState :=
      { identityPeers := [(rName, idB.publicKey.serialize)]
        sessions := [(addressTextBytes rName rDev,
          CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) { g with session := sA' })] }
    cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries coins.toList pt ∧
    cliRunEval hops fs0.entries (.send rName rDev) {} pt coins.toList =
      .ok (st', encodeSendWire (.preKey pksm sm.addresses)) ∧
    CommitStoresValid fs0.entries st' ∧
    (encodeSendWire (.preKey pksm sm.addresses)).length < 2 ^ 64 ∧
    cliExecEval (cliRunEval hops) cmd fs0 coins.toList pt =
      .exited 0 (encodeSendWire (.preKey pksm sm.addresses))
        (CryptoVerification.SignalSession.fsView
          { fs0 with entries := commitStoresEntries fs0.entries st' }) := by
  intro inp fs0 cmd rName rDev serAddrsAB sm pksm st'
  rcases hhops with ⟨stk, rfl⟩
  have hpair := validAddressPair_partyAddress
  have hdomF := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hdom
  have hlaws := cliProtocolFullLawsFor_holds
  have hb := reachPqFor_session_clone_bounds hR rfl
  have hparts := sessionDataParts_reachPqFor hR rfl
  have hser_sd : PoolSerializeBounded [] (some (applyOtrProto otr1 (.ofSession (pqSessionOf x g)))) :=
    hlaws.sessSerBounded_of_bounded [] _ (by simp) nofun
      (sessionDataBounded_of_parts (sessionDataParts_applyOtrProto hparts hnew_le))
  set lName := bytesOfString (partyAddress .A).name
  set lDev := BitVec.ofNat 8 (partyAddress .A).device
  have hst_p : stA.party = .A := by rw [hstA]
  have hst_peer : stA.peerId = some idB := by rw [hstA]
  have hst_sess : stA.session = some (x, g) := by rw [hstA]
  have hfs0_eq : fs0.entries = (Arm64.Process.initFsState (CryptoVerification.SignalSession.cliProcessInputs
      (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) stA cmd [] coins.toList pt))).entries := by
    dsimp only [fs0, inp, cmd]
    rw [← pqSendInputsFor_partyAddress]; unfold pqSendInputsFor; rw [hst_p]; rfl
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := stA) (cmd := cmd) (extra := [])
    (coins := coins.toList) (stdin := pt) hpair (by intro _ h; cases h) (by intro _ h; cases h)
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdomF (cmd := cmd) (extra := [])
    (coins := coins.toList) (stdin := pt) (by intro _ h; cases h) (by intro _ h; cases h)
  have hstores := storesEval_pqInputsFor hpair hdomF (cmd := cmd) (extra := [])
    (coins := coins.toList) (stdin := pt) (by intro _ h; cases h) (by intro _ h; cases h)
  have hres_own : resolveOwnAddress? fs0.entries [] = some (lName, lDev) := by
    rw [hfs0_eq]; have h := hstores.1; rw [hst_p] at h; exact h
  have hpeer : evalPeerIdentity fs0.entries [] rName = some (some idB) := by
    rw [hfs0_eq]; have h := hstores.2.2.2.1; rw [hst_p, hst_peer] at h; exact h
  have hload' : evalLoadSession sops.sessDec fs0.entries [] rName rDev =
      some (some ([], some (.ofSession (pqSessionOf x g)))) := by
    rw [hfs0_eq, hsops_dec]; rw [hst_p, hst_sess] at hload; exact hload
  have hp_len (Q : Party) : (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) Q).name).length ≤ 8180 := by
    cases Q <;> decide
  have hcoins64 : coins.toList.length = 64 := coins.toList_length
  have hdom_enc : ratchetEncDom realCrypto.F realPqxdhPrims.K pops sops fs0.entries pt rName rDev
      lName lDev [] [] [] coins.toList := by
    refine ⟨hp_len .B, hp_len .A,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
      by rw [hfs0_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by rw [hfs0_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by simp, by simp, fun bs hg hne => by
        rw [hfs0_eq] at hg
        have hdes := sessDeserBounded_pqInputsFor (st := stA) (cmd := cmd) (extra := [])
          (coins := coins.toList) (stdin := pt) (bs := bs) hlaws hpair hdomF
          (by intro _ h; cases h) (by intro _ h; cases h)
        rw [hst_p] at hdes
        rw [hsops_deser]; exact hdes hg hne, ?_⟩
    intro prev curr hls
    rw [hload'] at hls; simp only [Option.some.injEq, Prod.mk.injEq] at hls
    rcases hls with ⟨rfl, rfl⟩
    refine ⟨rfl, fun sd hsd => ?_⟩
    injection hsd with hsd'; subst hsd'
    refine ⟨by dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem]
               simp [IdentityKey.serialize, PublicKey.serialize],
      fun p hp0 => ?_, fun otr hotr => ?_, ?_⟩
    · dsimp only [ProtoSessionData.ofSession, pqSessionOf] at hp0
      simp only [hpend, ↓reduceIte, Option.map_some, Option.some.injEq] at hp0; subst hp0
      dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoPendingPreKeyData.ofModel]
      rw [hb.2.2.2.2.2.2.2.2.2.1]; decide
    · rw [hotr_eq] at hotr; injection hotr with hotr'; subst hotr'
      refine ⟨hb.2.2.2.2.2.2.1, ?_, fun _ => hsend_pre _, fun _ => hsend_pre _, fun serAddrs sm0 otr' henc => ?_⟩
      · have hle := hb.2.2.2.1; dsimp only [ProtoSessionData.ofSession, pqSessionOf] at hle
        rw [hpqr_eq]; exact Nat.le_trans hle (by decide)
      · rw [hotr_eval serAddrs] at henc
        injection henc with hp'; rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
        refine ⟨by rw [hpops_after, hsops_ser, hlaws.otrSessionAfter_apply]; exact hser_sd,
          by rw [hsops_ser]; exact hser_sd,
          fun opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun hser_le => ?_⟩
        unfold PksmNewBounded optKyberLen
        rw [hpops_unack, hlaws.unackEval_ofSession hR rfl, hpend] at hun
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hun
        rcases hun with ⟨_, hkpk, _, _, _, hkyb, _⟩
        have hopt_le : (match kpkId, kyberCtOpt with
            | some _, some bs => 16 + bs.length | _, _ => 0) ≤ 1600 := by
          rw [← hkpk, ← hkyb]; cases hxk : x.kyber with
          | none => simp
          | some ky => dsimp only [Option.map]; rw [hb.2.2.2.2.2.2.2.2.2.2.2.2.2 ky hxk]; decide
        have hsm_b := hsm_len serAddrs hser_le
        cases kpkId <;> cases kyberCtOpt <;> dsimp only at hopt_le ⊢ <;> omega
    · intro opkId kpkId tvSec tvNsec bk kyberCtOpt spkId hun
      rw [hpops_unack, hlaws.unackEval_ofSession hR rfl, hpend] at hun
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hun
      rcases hun with ⟨_, _, htvS, htvN, _, hkyb, _⟩
      refine ⟨by rw [← htvS, hb.2.2.2.2.2.2.2.2.2.1]; decide,
        by rw [← htvS, hb.2.2.2.2.2.2.2.2.2.1]; decide, by rw [← htvN]; decide,
        by rw [← hkyb]; intro bs hbs; cases hxk : x.kyber with
          | none => simp [hxk] at hbs
          | some ky => simp [hxk] at hbs; subst hbs; rw [hb.2.2.2.2.2.2.2.2.2.2.2.2.2 ky hxk]; decide⟩
  have hfull_dom : ratchetEncFullDom realCrypto.F realPqxdhPrims.K pops sops fs0.entries pt
      rName rDev lName lDev [] [] [] coins.toList := by
    refine ⟨hdom_enc, fun prev sd otr hls hotr => ?_⟩
    rw [hload'] at hls; simp only [Option.some.injEq, Prod.mk.injEq] at hls
    rcases hls with ⟨_, rfl⟩
    rw [hotr_eq] at hotr; injection hotr with hotr'; subst hotr'
    exact ⟨by
        rw [hsops_pqr]
        exact hlaws.otrPqrValid_topStateTight _
          (by rw [hpqr_eq]; exact reachPqFor_topStateTight hR),
      (fun h => by rw [h] at hidx0; cases hidx0), hterm⟩
  have hserAddrs_eq : serializeProtocolAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse
      lName (BitVec.zeroExtend 32 lDev) rName (BitVec.zeroExtend 32 rDev) = some serAddrsAB := by
    have h1 := serializeAddrs_send_for realPEParams (partyAddress .A) (partyAddress .B) hpair .A
    dsimp only [addrOfParty, Party.other] at h1; rw [pqxdhSessionParamsFor_partyAddress] at h1
    exact h1.trans (serializedAddressesFor_eq_serializeAddresses
      (validCliAddress_partyAddress .A) (validCliAddress_partyAddress .B))
  have henc_val : ratchetEncEval realCrypto.F realPqxdhPrims.K pops sops fs0.entries pt
      rName rDev lName lDev [] [] [] coins.toList =
      .ok (.preKey pksm sm.addresses, [], [(rName, idB.publicKey.serialize)],
        [(addressTextBytes rName rDev,
          CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) { g with session := sA' })]) := by
    unfold ratchetEncEval
    obtain ⟨hrem_ne, hrem_dec⟩ := decodeIdentityKey_ofSession_remote x g idB hrem
    rw [hload']; dsimp only; rw [hotr_eq]; dsimp only
    simp only [hrem_ne, Bool.false_eq_true, ↓reduceIte, hrem_dec, Except.map]
    have hunack : pops.unackEval (.ofSession (pqSessionOf x g)) =
        some (some (x.pending.preKeyId, x.kyber.map (·.preKeyId),
          0#64, 0#32, x.pending.baseKey, x.kyber.map (·.ciphertext), x.pending.signedPreKeyId)) := by
      rw [hpops_unack, hlaws.unackEval_ofSession hR rfl, hpend, hb.2.2.2.2.2.2.2.2.2.1]; rfl
    rw [hunack]; dsimp only
    have htv_ok : ((0#64 + 2592000#64 : BitVec 64).slt 0#64) = false := by decide
    simp only [htv_ok, hpan, hidx0, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hserAddrs_eq]
    rw [hotr_eval]; dsimp only
    have hpksm_ok : ∀ ky, pops.pksmBuild otr1.sessionVersion
        (ProtoSessionData.ofSession (pqSessionOf x g)).localRegistrationId
        x.pending.preKeyId x.pending.signedPreKeyId ky x.pending.baseKey otr1.localIdentityKey sm =
        .ok (CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new currentVersion
          x.localRegistrationId x.pending.preKeyId x.pending.signedPreKeyId
          ky x.pending.baseKey idA sm) := fun _ => by
      rw [hpops_pksm, hlaws.pksmBuild_eq, hver1, hid1]; rfl
    rw [hpksm_ok]; dsimp only; unfold ratchetEncFinish; rw [hpeer]; dsimp only
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hser_eq : sops.sessEnc [] (some (applyOtrProto otr1 (.ofSession (pqSessionOf x g)))) =
        some (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => x) { g with session := sA' }) := by
      rw [hsops_enc, hga_eq]; exact hlaws.sessEnc_curr hR' rfl
    rw [hser_eq]; dsimp only [pksm]; cases x.kyber <;> rfl
  have hsm_ab_len : sm.serialized.length ≤ pt.length + 512 :=
    hsm_len (some serAddrsAB) (by
      rintro _ ⟨rfl⟩
      have h36 : (serializeAddresses (partyAddress .A) (partyAddress .B)).length = 36 := by decide
      exact Nat.le_trans (Nat.le_of_eq h36) (by decide))
  have hcm_len : ∀ cm c1 c2 c3,
      ratchetEncEval realCrypto.F realPqxdhPrims.K pops sops fs0.entries pt
        rName rDev lName lDev [] [] [] coins.toList = .ok (cm, c1, c2, c3) →
      cmSerializedLen cm ≤ pt.length + 65536 := by
    intro cm c1 c2 c3 hok
    rw [henc_val] at hok; injection hok with hp'; rcases Prod.mk.inj hp' with ⟨rfl, _⟩
    exact cmSerializedLen_preKey_le x idA sm pt (by omega) hsm_ab_len hb.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hcommit_ok : CommitStoresValid fs0.entries st' := by
    rw [hfs0_eq]
    have h := (commit_peer_session_fsView_for (W := realPEParams)
      (aA := partyAddress .A) (aB := partyAddress .B) (st := stA) (cmd := cmd) (extra := [])
      (coins := coins.toList) (stdin := pt) hpair (by intro _ h; cases h) (by intro _ h; cases h) idB x
      { g with session := sA' }
      (by have := reachPqFor_encodeRecord_le_1209331_of_eq (g := { g with session := sA' }) hR' rfl
          unfold Arm64.FS_SAFE_MAX_FILESIZE; omega)).1
    rw [hst_p] at h; exact h
  have hcoins_cap : coins.toList.length ≤ LibsignalBinary.Proofs.Cli.IoDefs.FILE_CAP := by
    unfold LibsignalBinary.Proofs.Cli.IoDefs.FILE_CAP; omega
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run
    (rd := cliRunDom (defaultHrmModelOps pops sops stk))
    (re := cliRunEval (defaultHrmModelOps pops sops stk))
    cmd (partyAddress .B) fs0 coins.toList pt (validCliAddress_of_pair hpair .B) rfl hcoins_cap
    (by dsimp only [cmdWithinStdinCap, cmd]; simp; unfold LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP; omega)
    (by dsimp only [cmdIsSend, cmd]; simp; unfold CryptoVerification.SignalSession.maxPlaintextBytes; omega)
    (by
      dsimp only [cmdToCallVal, cmdEffInput, cliRunDom, defaultHrmModelOps, concreteHrmModelOps, cmd]
      rw [hres_own]; dsimp only
      exact ⟨by rw [hfs0_eq]; exact hdvr.1 [] nofun, hfull_dom, hcm_len⟩)
    (by
      intro st0 out hok
      dsimp only [cmdToCallVal, cmdEffInput, cliRunEval, defaultHrmModelOps, concreteHrmModelOps, cmd] at hok
      rw [hres_own] at hok; dsimp only at hok
      rw [henc_val] at hok; injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩; exact hcommit_ok)
  have heval_run : cliRunEval (defaultHrmModelOps pops sops stk)
      fs0.entries (.send rName rDev) {} pt coins.toList =
      .ok (st', encodeSendWire (.preKey pksm sm.addresses)) := by
    dsimp only [cliRunEval, defaultHrmModelOps, concreteHrmModelOps]
    rw [hres_own]; dsimp only; rw [henc_val]
  have hout_lt : (encodeSendWire (.preKey pksm sm.addresses)).length < 2 ^ 64 := by
    have hcm := hcm_len _ _ _ _ henc_val
    dsimp only [encodeSendWire, cmSerializedLen] at hcm ⊢
    simp only [List.length_cons] at hcm ⊢; omega
  refine ⟨hpre, heval_run, hcommit_ok, hout_lt, ?_⟩
  rw [hev]; dsimp only [cmdToCallVal, cmdEffInput, cmd]; rw [heval_run]

end BugInjection.Proofs.Computational.Tier1b.WitnessCommon
