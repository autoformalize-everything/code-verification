/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.Refinement.Cli.RecvWhisperNonVacuityBase -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.Composed.Cli.SDet
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendRecordInj
import Symbolic.Proofs.Swarm.CREF.Cli.TopSlots
import Symbolic.Proofs.Swarm.CREF.TR.PureSessionBounds
import Symbolic.Proofs.Tests.Refinement.Cli.ExternWitness

/-!
# Concrete SPQR-ON Non-Vacuity Roundtrip

Proves `pqRecvWhisper_nonvacuous_spqr_on`: starting from empty-session `PqParty` states, running
the 5-step CLI model sequence with SPQR V1 active (`pqInitModel`, prekey `pqSendModel`,
`pqRecvPrekeyModel`, whisper `pqSendModel`, and `pqRecvWhisperModel`) succeeds with a non-empty V1
SPQR ratchet state. Also proves `pqModelPost_recvWhisper_nonvacuous_spqr_on`, showing satisfiability
of `PqModelPost` on an accepted SPQR-ON whisper `recv` call inside `PqxdhPartyInSpecDomain`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Refinement.Cli.NonVacuityHelpers

open DY.Libsignal (HwBytes)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession
open CryptoVerification.LibsignalSpqrV1 (Authenticator Chain ChainEpochDirection ChainPB ChainParams
  Chunk GF16 HkdfFn KeyHistory PolyDecoder PolyEncoder PolynomialEncoder PqRatchetState
  PqRatchetStatePB ProtoAuthenticator SortedSetPt SpqrApiDeps SpqrApiResult V1State
  VersionNegotiationPB chainFrom chainFromVersionNegotiation decodeState messageKeyToSalt?
  msgPreamble pbToPqRatchetState protoPolyDecoderToPb protoPolyEncoderToPb recvKeyToSalt?
  sendPanicsPureB spqrAuthApi spqrDeps spqrHkdfWith spqrPolyApi spqrV1 spqrV1_eq stateVersion
  toSpqrModel)
open SignalPqxdh.Model (initiateKeys)

set_option maxRecDepth 32768

/-! ## Step 1: Handshake and `pqInitModel` on Alice -/

private def nvIdA : KeyPair := keyPairOf nvW.C nvStA0.me.idPriv
private def nvIdB : KeyPair := keyPairOf nvW.C nvStB0.me.idPriv
private def nvSpkB : KeyPair := keyPairOf nvW.C nvKeysB.spkPriv
private def nvBaseA : KeyPair := keyPairOf nvW.C (List.Vector.replicate 32 5#8)
private def nvEphA : KeyPair := KeyPair.generate nvW.C (HKDF.bytesToKey32 (List.replicate 32 5#8))
private def nvKey0 : BitVec 256 := HKDF.bytesToKey32 (ofU8 SignalPqxdh.sha256InitState)
private def nvPA : BitVec 256 × BitVec 256 := Ratchet.rootKdf nvCrypto.F nvKey0 (List.replicate 32 1#8)

private def nvHdr : SignalPqxdh.HandshakeHdr :=
  { ikAPk := vecU8 nvIdA.publicKey.bytes, ekAPk := vecU8 nvBaseA.publicKey.bytes,
    spkId := u32 1#32, opkId? := none, pqspkId := u32 2#32, kemCt := vecU8 nvVec1568 }

private theorem initiateKeys_of_eqs (P : SignalPqxdh.Primitives) (inp : SignalPqxdh.InitiateKeysInput)
    (ss kemCt ekAPk : SignalPqxdh.Bytes) (dk : SignalPqxdh.DRKey) (htrust : inp.trustedPeer = true)
    (hopk : inp.bundle.opkB? = none)
    (hsig1 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeEC inp.bundle.spkB) inp.bundle.spkSig = true)
    (hsig2 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB) inp.bundle.pqspkSig = true)
    (hkem : P.kemEncaps inp.bundle.pqspkB inp.kemCoins = some (ss, kemCt)) (hbase : P.x25519Base inp.ekASk = ekAPk)
    (h1 : (P.x25519 inp.ikASk inp.bundle.spkB != List.replicate 32 0) = true)
    (h2 : (P.x25519 inp.ekASk inp.bundle.ikB != List.replicate 32 0) = true)
    (h3 : (P.x25519 inp.ekASk inp.bundle.spkB != List.replicate 32 0) = true)
    (hkdf : P.hkdfDerive96 (SignalPqxdh.buildSecrets (P.x25519 inp.ikASk inp.bundle.spkB)
      (P.x25519 inp.ekASk inp.bundle.ikB) (P.x25519 inp.ekASk inp.bundle.spkB) none ss) = dk) :
    initiateKeys P inp = some (dk,
      { ikAPk := inp.ikAPk, ekAPk := ekAPk, spkId := inp.bundle.spkId,
        opkId? := none, pqspkId := inp.bundle.pqspkId, kemCt := kemCt }) := by
  unfold initiateKeys
  simp only [htrust, hopk, hsig1, hsig2, hkem, hbase, h1, h2, h3, hkdf, SignalPqxdh.dhOptNonZero,
    «guard», bind, Bind.bind, Option.bind, pure, Pure.pure, Option.map, eq_self, ↓reduceIte]

private theorem nv_initiateKeys :
    initiateKeys (modelPrims nvX nvW) (initiateInput nvW nvStA0.me nvBundleB nvTapeA) = some (nvDk, nvHdr) := by
  have hkem : (modelPrims nvX nvW).kemEncaps (vecU8 nvVec1568) (vecU8 (initiateKemCoins nvTapeA)) =
      some (vecU8 (List.Vector.replicate 32 1#8), vecU8 nvVec1568) := by
    have hpkLen : ((vecU8 nvVec1568).length == SignalPqxdh.kyberPkLen) = true := by rw [vecU8_length]; rfl
    dsimp only [modelPrims, blockLevelPrims, nvW]; simp only [hpkLen, ↓reduceIte]; rw [nvVec1568_eq]
  have hxBne : ∀ a b, ((modelPrims nvX nvW).x25519 a b != List.replicate 32 0) = true := fun _ _ => rfl
  have hinp : initiateInput nvW nvStA0.me nvBundleB nvTapeA =
      { ikASk := vecU8 nvIdA.privateKey.bytes, ikAPk := vecU8 nvIdA.publicKey.bytes,
        ekASk := toU8 (nvTapeA.toList.take 32), kemCoins := vecU8 (initiateKemCoins nvTapeA),
        trustedPeer := true,
        bundle := {
          ikB := vecU8 nvIdB.publicKey.bytes, spkId := u32 1#32,
          spkB := vecU8 nvSpkB.publicKey.bytes, spkSig := vecU8 nvSigZero64, opkB? := none,
          pqspkId := u32 2#32, pqspkB := vecU8 nvVec1568, pqspkSig := vecU8 nvSigZero64 } } := by
    dsimp only [initiateInput, nvBundleB, honestBundle, nvKeysB, nvIdA, nvIdB, nvSpkB]
    rw [nvVec1568_eq]; rfl
  rw [hinp]
  exact initiateKeys_of_eqs (modelPrims nvX nvW) _ _ _ _ nvDk rfl rfl (sigVerify_nv_sigZero64 _ _)
    (sigVerify_nv_sigZero64 _ _) hkem rfl (hxBne _ _) (hxBne _ _) (hxBne _ _) (hkdfDerive96_nv _)

private def nvPqA0 : HwBytes := (pqxdhSpqrSession nvW).init .a2b nvKey0
private def nvPqB0 : HwBytes := (pqxdhSpqrSession nvW).init .b2a nvKey0

private def nvSA0 : SessionState HwBytes :=
  (((SessionState.new currentVersion ⟨nvIdA.publicKey⟩ ⟨nvIdB.publicKey⟩ nvPA.1
      nvPqA0).addReceiverChain ⟨nvSpkB.publicKey.bytes⟩ ⟨nvKey0, 0#32⟩).setSenderChain
    nvEphA ⟨nvPA.2, 0#32⟩).setUnacknowledgedPreKeyMessage

private def nvXA : RecordExtras := initiatorRecordExtras nvStA0.me nvBundleB nvBaseA.publicKey nvVec1568
private def nvStA1 : PqParty :=
  { nvStA0 with peerId := some ⟨nvIdB.publicKey⟩, session := some (nvXA, ⟨.A, nvSA0, 0, [0]⟩) }

private theorem nv_step1_init : pqInitModel nvX nvW nvStA0 nvBundleB nvTapeA = some (some (nvStA1, [])) := by
  unfold pqInitModel initiateState
  rw [show nvStA0.trusts ⟨⟨nvBundleB.idPub⟩⟩ = true from rfl]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [show nvStA0.party = .A from rfl, nv_initiateKeys]; dsimp only
  rw [show (nvTapeA.toList.drop 160).take 32 = List.replicate 32 5#8 from rfl]
  have hinitSess : initializeInitiatorSession nvW.C (pqxdhSpqrSession nvW)
      ⟨(keyPairOf nvW.C nvStA0.me.idPriv).publicKey⟩ ⟨⟨nvBundleB.idPub⟩⟩ ⟨nvBundleB.spkPub⟩
      nvKey0 nvKey0 nvKey0 (HKDF.bytesToKey32 (List.replicate 32 5#8)) =
      .ok (((SessionState.new currentVersion ⟨nvIdA.publicKey⟩ ⟨nvIdB.publicKey⟩ nvPA.1
          nvPqA0).addReceiverChain ⟨nvSpkB.publicKey.bytes⟩ ⟨nvKey0, 0#32⟩).setSenderChain
        nvEphA ⟨nvPA.2, 0#32⟩) := rfl
  change (match initializeInitiatorSession nvW.C (pqxdhSpqrSession nvW)
      ⟨(keyPairOf nvW.C nvStA0.me.idPriv).publicKey⟩ ⟨⟨nvBundleB.idPub⟩⟩ ⟨nvBundleB.spkPub⟩
      nvKey0 nvKey0 nvKey0 (HKDF.bytesToKey32 (List.replicate 32 5#8)) with
    | .error _ => none | .ok _ => _) = _
  rw [hinitSess]; dsimp only [nvHdr]; rw [u8Vec_vecU8, u8Vec_vecU8]; rfl

/-! ## Step 2: SPQR V1 First Send and `pqSendModel` on Alice -/

private def nvAuth0 : Authenticator := Authenticator.new nvCrypto.F (HMAC.keyToBytes32 nvKey0) 1#64

private def nvVnA : VersionNegotiationPB :=
  { authKey := HMAC.keyToBytes32 nvKey0, direction := 0#32, minVersion := 1#32,
    chainParams := some ChainParams.default.intoPb }

private def nvHdrMac : HwBytes := nvAuth0.macHdrUnchecked nvCrypto.F 1#64 (List.replicate 64 0#8)
private def nvPe0 : PolyEncoder :=
  match PolyEncoder.encodeBytes (List.replicate 64 0#8 ++ nvHdrMac) with
  | .ok (.ok enc) => enc | _ => default
private def nvPe1Chunk : PolyEncoder × Chunk :=
  match nvPe0.nextChunk with | .ok p => p | .error _ => (default, default)
private def nvChA0 : Chain :=
  match chainFromVersionNegotiation (spqrHkdfWith nvCrypto.F) nvVnA with
  | .ok c => c | .error _ => default
private def nvChA1Key : Chain × (BitVec 32 × HwBytes) :=
  match nvChA0.sendKey (spqrHkdfWith nvCrypto.F) 0#64 with
  | .ok res => res | .error _ => (default, (0#32, []))

private def nvUcPb : V1State.Unchunked.HeaderSent :=
  { epoch := 1#64, auth := some nvAuth0.intoPb, ek := nvEk1152, dk := nvDk2400 }
private def nvPePb : PolynomialEncoder := protoPolyEncoderToPb nvPe1Chunk.1.intoPb
private def nvKsPb : V1State.Chunked.KeysSampled := { uc := some nvUcPb, sendingHdr := some nvPePb }
private def nvV1Pb : V1State := { innerState := some (.keysSampled nvKsPb) }
private def nvPbA1 : PqRatchetStatePB V1State :=
  { inner := some nvV1Pb, versionNegotiation := some nvVnA, chain := some nvChA1Key.1.intoPb }

private def nvPqA1 : HwBytes := (spqrDeps nvCrypto.F nvMlKem).encodeState nvPbA1
private def nvSalt1 : Option (List.Vector (BitVec 8) 32) :=
  match messageKeyToSalt? (some nvChA1Key.2.2) with | some s => s | none => none
private def nvChunk0 : Chunk := { index := 0#16, data := ⟨List.replicate 32 0#8, rfl⟩ }
private def nvPqMsg1 : HwBytes :=
  (spqrDeps nvCrypto.F nvMlKem).msgSerialize { epoch := 1#64, payload := .hdr nvChunk0 } nvChA1Key.2.1

private theorem spqr_send_v1 (D : SpqrApiDeps) (hkdf : HkdfFn)
    (stateBytes tape tape' msgTail : HwBytes) (pb : D.V1StatePB) (vn : VersionNegotiationPB)
    (st0 st1 : D.States) (msg : D.MessageV1) (ch0 ch2 : Chain) (idx : BitVec 32) (msgKey : HwBytes)
    (hdec : decodeState D stateBytes = .ok { inner := some pb, chain := none, versionNegotiation := some vn })
    (hfrom : D.statesFromPb pb = .ok st0) (hsend : D.statesSend st0 tape = (.ok (msg, none, st1), tape'))
    (hvn : vn.minVersion = 1#32) (hch : chainFromVersionNegotiation hkdf vn = .ok ch0) (hep : D.msgEpoch msg = 1#64)
    (hsk : ch0.sendKey hkdf (1#64 - 1#64) = .ok (ch2, (idx, msgKey))) (hser : D.msgSerialize msg idx = 1#8 :: msgTail)
    (hne : msgKey.isEmpty = false) :
    (CryptoVerification.LibsignalSpqrV1.send D hkdf stateBytes tape).1 = .ok
      { state := D.encodeState {
          inner := some (D.statesIntoPb st1), versionNegotiation := some vn,
          chain := some ch2.intoPb },
        msg := 1#8 :: msgTail, key := some msgKey } := by
  cases D; cases vn; dsimp only at *; subst hvn; unfold CryptoVerification.LibsignalSpqrV1.send
  simp only [hdec, hfrom, hsend, CryptoVerification.LibsignalSpqrV1.sendAfterStates,
    CryptoVerification.LibsignalSpqrV1.Version.toI32, CryptoVerification.LibsignalSpqrV1.Version.toU8,
    SpqrApiResult.ofError, SpqrApiResult.ofChainResult, Bind.bind, Except.bind, Pure.pure, Except.pure,
    show BitVec.slt (0#32 : BitVec 32) 1#32 = true from rfl, hch, hep,
    show ((1#64 : BitVec 64) == 0#64) = false from rfl, hsk, hser,
    show ((1#8 : BitVec 8) != 1#8) = false from rfl, hne, Bool.false_eq_true, ↓reduceIte]

private theorem nv_spqrSend1 : (pqxdhSpqrSession nvW).send nvPqA0 nvCoins64A = some (nvPqA1, nvSalt1, nvPqMsg1) ∧
    (pqxdhSpqrSession nvW).sendPanics nvPqA0 nvCoins64A = false := by
  let D := spqrDeps nvCrypto.F nvMlKem
  let pb0A : D.V1StatePB := { innerState := some (.keysUnsampled { uc := some { epoch := 1#64, auth := some nvAuth0.intoPb } }) }
  let st0A : D.States := .keysUnsampled { uc := { epoch := 1#64, auth := nvAuth0 } }
  let st1 : D.States := .keysSampled
    { uc := { epoch := 1#64, auth := nvAuth0, ek := nvEk1152, dk := nvDk2400 }, sending_hdr := nvPe1Chunk.1 }
  have hgen : CryptoVerification.LibsignalSpqrV1.generate nvMlKem nvCoins64A =
      .ok ({ ek := nvEk1152, dk := nvDk2400, hdr := List.replicate 64 0#8 }, []) := by
    have hg0 : CryptoVerification.LibsignalSpqrV1.generate nvMlKem nvCoins64A =
        .ok ({
          ek := (nvMlKem.fromSeed nvSeedA).2.1.toList, dk := (nvMlKem.fromSeed nvSeedA).2.2.toList,
          hdr := (nvMlKem.fromSeed nvSeedA).1.toList }, []) := rfl
    rw [hg0, nvEk1152_def, nvDk2400_def, nvMlKem_fromSeed_hdr]
  have hpe1 : spqrPolyApi.next_chunk nvPe0 = .ok (nvPe1Chunk.1, nvChunk0) := by
    have hp : spqrPolyApi.next_chunk nvPe0 = .ok nvPe1Chunk := rfl
    have hch : nvPe1Chunk.2 = nvChunk0 := by
      cases hchunk : nvPe1Chunk.2 with | mk idx d =>
        have hi : idx = 0#16 := by have h0 : nvPe1Chunk.2.index = 0#16 := rfl; rwa [hchunk] at h0
        have hd : d.toList = List.replicate 32 0#8 := by
          have h0 : nvPe1Chunk.2.data.toList = List.replicate 32 0#8 := rfl; rwa [hchunk] at h0
        subst hi; dsimp only [nvChunk0]; congr 1; exact List.Vector.eq _ _ hd
    rw [hp, ← hch]; rfl
  have hfrom0 : D.statesFromPb pb0A = .ok st0A := by
    dsimp only [D, pb0A, st0A, spqrDeps, CryptoVerification.LibsignalSpqrV1.liftStatesResult,
      CryptoVerification.LibsignalSpqrV1.States.from_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb,
      Functor.map, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [show (spqrAuthApi nvCrypto.F).from_pb nvAuth0.intoPb = nvAuth0 from Authenticator.fromPb_intoPb nvAuth0]
  have hstatesSend : D.statesSend st0A nvCoins64A =
      (.ok ({ epoch := 1#64, payload := .hdr nvChunk0 }, none, st1), []) := by
    dsimp only [D, st0A, st1, spqrDeps, CryptoVerification.LibsignalSpqrV1.States.send,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.send_hdr_chunk,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.send_header,
      CryptoVerification.LibsignalSpqrV1.expectEncodeBytes,
      CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
      CryptoVerification.LibsignalSpqrV1.liftSpqrPanic,
      liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [hgen]; dsimp only
    rw [show (spqrAuthApi nvCrypto.F).mac_hdr nvAuth0 1#64 (List.replicate 64 0#8) = .ok nvHdrMac from rfl]
    dsimp only
    rw [show spqrPolyApi.encode_bytes (List.replicate 64 0#8 ++ nvHdrMac) = .ok (.ok nvPe0) from rfl]
    dsimp only; conv => lhs; rw [hpe1]
    rfl
  obtain ⟨msgTail, hserD, hserEq⟩ : ∃ msgTail,
      D.msgSerialize { epoch := 1#64, payload := .hdr nvChunk0 } nvChA1Key.2.1 = 1#8 :: msgTail ∧
      1#8 :: msgTail = nvPqMsg1 := ⟨_, rfl, rfl⟩
  have htop : (CryptoVerification.LibsignalSpqrV1.send D (spqrHkdfWith nvCrypto.F) nvPqA0 nvCoins64A).1 =
      .ok { state := nvPqA1, msg := nvPqMsg1, key := some nvChA1Key.2.2 } := by
    rw [← hserEq]
    exact spqr_send_v1 D (spqrHkdfWith nvCrypto.F) nvPqA0 nvCoins64A [] msgTail pb0A nvVnA st0A st1 _
      nvChA0 nvChA1Key.1 nvChA1Key.2.1 nvChA1Key.2.2 rfl hfrom0 hstatesSend rfl rfl rfl rfl hserD rfl
  refine ⟨?_, ?_⟩
  · change ((spqrV1 nvCrypto.F nvMlKem).send nvPqA0 nvCoins64A) = _
    rw [spqrV1_eq]; dsimp only [toSpqrModel, CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqr]
    rw [htop]; rfl
  · change ((spqrV1 nvCrypto.F nvMlKem).sendPanics nvPqA0 nvCoins64A) = false
    rw [spqrV1_eq]; dsimp only [toSpqrModel, CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqr, sendPanicsPureB]
    rw [htop]

private def nvMk1 : MessageKeys :=
  ((⟨nvPA.2, 0#32⟩ : ChainKey).messageKeys nvCrypto.F).generateKeys nvCrypto.F nvSalt1

private def nvInnerMsg1 : SignalMessage :=
  SignalMessage.new nvCrypto.F protoSignalCodec currentVersion nvMk1.macKey
    ((pqxdhSessionParams nvW).sendAddrs .A) nvEphA.publicKey 0#32 0#32
    (aesCbcEncrypt nvCrypto.E nvMk1.cipherKey nvMk1.iv nvPt1) ⟨nvIdA.publicKey⟩ ⟨nvIdB.publicKey⟩ nvPqMsg1

private def nvSA1 : SessionState HwBytes :=
  { (((SessionState.new currentVersion ⟨nvIdA.publicKey⟩ ⟨nvIdB.publicKey⟩ nvPA.1
        nvPqA0).addReceiverChain ⟨nvSpkB.publicKey.bytes⟩ ⟨nvKey0, 0#32⟩).setSenderChain
      nvEphA ⟨HKDF.bytesToKey32 (Ratchet.chainHmac nvCrypto.F nvPA.2 Ratchet.chainKeySeed), 1#32⟩
    ).setUnacknowledgedPreKeyMessage with pqRatchetState := nvPqA1 }

private def nvM1 : PreKeyMessageFields :=
  { regId := 10#32, opkId := none, spkId := 1#32, kpkId := 2#32,
    kyberCt := List.Vector.replicate 1568 0#8, baseKey := nvBaseA.publicKey.bytes,
    idPub := nvIdA.publicKey.bytes, inner := nvInnerMsg1.serialized }

private def nvWire1 : HwBytes := wirePrekey :: nvM1.bytes
private def nvStA2 : PqParty :=
  { nvStA1 with peerId := some ⟨nvIdB.publicKey⟩, session := some (nvXA, ⟨.A, nvSA1, 0, [0]⟩) }

private theorem nv_msgEncrypt1 : SessionState.messageEncrypt nvW.C protoSignalCodec (pqxdhSpqrSession nvW)
    ((pqxdhSessionParams nvW).sendAddrs .A) nvPt1 nvCoins64A nvSA0 = (.ok nvInnerMsg1, nvSA1) := by
  have hFrom : Mut.exec OutgoingTripleRatchet.fromSessionState nvSA0 =
      (.ok ⟨nvEphA, ⟨nvPA.2, 0#32⟩, 0, nvPqA0, currentVersion, ⟨nvIdA.publicKey⟩, ⟨nvIdB.publicKey⟩⟩,
       { nvSA0 with pqRatchetState := [] }) := rfl
  unfold SessionState.messageEncrypt; rw [hFrom]
  dsimp only [OutgoingTripleRatchet.encrypt, Mut.exec, ExceptT.run, StateT.run, Id.run,
    monadLift, MonadLift.monadLift, MonadLiftT.monadLift, liftM, ExceptT.lift, Functor.map, StateT.map,
    bind, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, pure, Pure.pure, ExceptT.pure,
    StateT.bind, StateT.pure, get, getThe, MonadStateOf.get, StateT.get]
  rw [nv_spqrSend1.2]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [nv_spqrSend1.1]; rfl

private theorem nv_step2_sendA : pqSendModel nvW nvStA1 nvPt1 nvCoins64A = some (some (nvStA2, nvWire1)) := by
  unfold pqSendModel
  have hbody : firstMessageBody nvXA nvSA0 nvInnerMsg1 = nvM1.bytes := by
    dsimp only [firstMessageBody, nvXA, initiatorRecordExtras, nvBundleB, honestBundle, nvKeysB,
      PreKeyMessageFields.bytes, nvM1, nvStA0]
    rw [← nvVec1568_eq]; rfl
  simp only [nvStA1, nv_msgEncrypt1, show nvSA0.remoteIdentity = some ⟨nvIdB.publicKey⟩ from rfl,
    PqParty.trusts, nvStA0, show nvSA0.pendingPreKey = true from rfl, hbody, ↓reduceIte]
  rfl

/-! ## Shared SPQR V1 Receive, Ratchet-Step, and Protobuf-Decode Helpers -/

private def stepCedNext (hkdf : HkdfFn) (ced : ChainEpochDirection) : ChainEpochDirection × HwBytes :=
  match ced.nextKey hkdf with | .ok (ced', (_, out)) => (ced', out) | .error _ => (default, [])

private def stepChainRecv0 (hkdf : HkdfFn) (c : Chain) : Chain × HwBytes :=
  match c.links with
  | [link] => let (recv', out) := stepCedNext hkdf link.recv; ({ c with links := [{ link with recv := recv' }] }, out)
  | _ => (default, [])

private theorem chain_recvKey_zero_one (hkdf : HkdfFn) (c : Chain) (link nextBytes)
    (hep : c.epochIdx 0#64 = .ok 0) (hlinks : c.links = [link])
    (hrecv : link.recv = { ctr := 0#32, next := nextBytes, prev := { data := [] } })
    (hnext : nextBytes.length = 32) (hparams : c.params = ChainParams.default.intoPb) :
    c.recvKey hkdf (1#64 - 1#64) 1#32 = .ok (stepChainRecv0 hkdf c) := by
  have hadv : ChainEpochDirection.keyAdvanceLoop hkdf { ctr := 0#32, next := nextBytes, prev := { data := [] } }
      1#32 ChainParams.default.intoPb = .ok { ctr := 0#32, next := nextBytes, prev := { data := [] } } := by
    unfold ChainEpochDirection.keyAdvanceLoop; simp
  have hced : ChainEpochDirection.key hkdf { ctr := 0#32, next := nextBytes, prev := { data := [] } } 1#32
      ChainParams.default.intoPb = .ok (stepCedNext hkdf { ctr := 0#32, next := nextBytes, prev := { data := [] } }) := by
    unfold ChainEpochDirection.key stepCedNext ChainEpochDirection.nextKey
    simp only [show ¬ ((1#32 : BitVec 32) < 0#32) from (fun h => nomatch h),
      show ((1#32 : BitVec 32) == 0#32) = false from rfl,
      show ¬ ((1#32 - 0#32 : BitVec 32) > ChainParams.default.intoPb.maxJumpOrDefault) from (fun h => nomatch h),
      show ¬ ((0#32 : BitVec 32).toNat + ChainParams.default.intoPb.maxOooKeysOrDefault.toNat ≥ 2 ^ 32) from (fun h => nomatch h),
      show ¬ ((1#32 : BitVec 32) > 0#32 + ChainParams.default.intoPb.maxOooKeysOrDefault) from (fun h => nomatch h),
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure, hadv,
      show KeyHistory.gc { data := [] } 0#32 ChainParams.default.intoPb = .ok { data := [] } from rfl]
    dsimp only [CryptoVerification.LibsignalSpqrV1.ChainResult.ofPanic, ChainEpochDirection.nextKeyInternal]
    simp only [hnext, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      show ((0#32 : BitVec 32) == 0xffffffff#32) = false from rfl]
  change c.recvKey hkdf 0#64 1#32 = .ok (stepChainRecv0 hkdf c)
  unfold Chain.recvKey stepChainRecv0
  simp only [show (0#64 == (0#64 : BitVec 64) && 1#32 == (0#32 : BitVec 32)) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure,
    CryptoVerification.LibsignalSpqrV1.ChainResult.ofError, hep, hlinks, List.getElem?_cons_zero,
    List.set, hrecv, hparams, hced]

private theorem spqr_recv_v1_ok (stateBytes msgBytes rem : HwBytes) (idx : BitVec 32)
    (pb : (spqrDeps nvCrypto.F nvMlKem).V1StatePB) (optChain : Option ChainPB)
    (vn : VersionNegotiationPB) (sckaMsg : (spqrDeps nvCrypto.F nvMlKem).MessageV1)
    (st0 st1 : (spqrDeps nvCrypto.F nvMlKem).States) (ch0 ch2 : Chain) (msgKey : HwBytes)
    (salt : Option (List.Vector (BitVec 8) 32))
    (hpre : msgPreamble msgBytes = .ok { version := 1#8, epoch := 1#64, index := idx, remaining := rem })
    (hdec : decodeState (spqrDeps nvCrypto.F nvMlKem) stateBytes =
      .ok { inner := some pb, versionNegotiation := some vn, chain := optChain })
    (hvn : vn.minVersion = 1#32)
    (hdeser : (spqrDeps nvCrypto.F nvMlKem).msgDeserialize 1#64 rem = .ok sckaMsg)
    (hfrom : (spqrDeps nvCrypto.F nvMlKem).statesFromPb pb = .ok st0)
    (hrecv : (spqrDeps nvCrypto.F nvMlKem).statesRecv st0 sckaMsg = .ok (none, st1))
    (hchFrom : chainFrom (spqrHkdfWith nvCrypto.F) optChain (some vn) = .ok ch0)
    (hchRecv : ch0.recvKey (spqrHkdfWith nvCrypto.F) (1#64 - 1#64) idx = .ok (ch2, msgKey))
    (hne : msgKey.isEmpty = false) (hkeyEq : recvKeyToSalt? (some msgKey) = some salt) :
    let outSt := (spqrDeps nvCrypto.F nvMlKem).encodeState
      { inner := some ((spqrDeps nvCrypto.F nvMlKem).statesIntoPb st1),
        versionNegotiation := none, chain := some ch2.intoPb }
    (pqxdhSpqrSession nvW).recv stateBytes msgBytes = .ok (outSt, salt) ∧
    (pqxdhSpqrSession nvW).recvPanics stateBytes msgBytes = false := by
  have htop : CryptoVerification.LibsignalSpqrV1.recv (spqrDeps nvCrypto.F nvMlKem)
      (spqrHkdfWith nvCrypto.F) stateBytes msgBytes =
      .ok {
        state := (spqrDeps nvCrypto.F nvMlKem).encodeState
          { inner := some ((spqrDeps nvCrypto.F nvMlKem).statesIntoPb st1),
            versionNegotiation := none, chain := some ch2.intoPb },
        key := some msgKey } := by
    cases vn; dsimp only at *; subst hvn; unfold CryptoVerification.LibsignalSpqrV1.recv; rw [hpre]
    simp only [SpqrApiResult.ofError, SpqrApiResult.ofChainResult, Bind.bind, Except.bind,
      Pure.pure, Except.pure, hdec, stateVersion, CryptoVerification.LibsignalSpqrV1.Version.toU8,
      show ¬ ((1#8 : BitVec 8) < (1#32 : BitVec 32).truncate 8) from (fun h => nomatch h),
      show (((1#8 : BitVec 8) != 1#8) && !true) = false from rfl,
      show ((1#8 : BitVec 8) == 0#8) = false from rfl,
      show ¬ ((1#8 : BitVec 8) > 1#8) from (fun h => nomatch h),
      show ((1#8 : BitVec 8) == 1#8) = true from rfl, hdeser, hfrom, hrecv,
      show ((1#64 : BitVec 64) == 0#64) = false from rfl, hchFrom, hchRecv, hne,
      Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · change ((spqrV1 nvCrypto.F nvMlKem).recv stateBytes msgBytes) = _
    rw [spqrV1_eq]; dsimp only [toSpqrModel, CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqr]
    rw [htop]; dsimp only; rw [hkeyEq]
  · change ((spqrV1 nvCrypto.F nvMlKem).recvPanics stateBytes msgBytes) = false
    rw [spqrV1_eq]
    dsimp only [toSpqrModel, CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqr,
      CryptoVerification.LibsignalSpqrV1.recvPanicsB, CryptoVerification.LibsignalSpqrV1.recvPanicsSaltB]
    rw [htop]

private theorem mut_exec_ensure_miss (C : Crypto) (rk : PublicKey) (coins : BitVec 256)
    (r0 r1 : RatchetState) (ck : ChainKey)
    (hf0 : r0.findReceiverChainKey rk = .ok none)
    (hdh : Mut.exec (RatchetState.dhRatchetStep C rk coins) r0 = (.ok ck, r1)) :
    Mut.exec (RatchetState.ensureReceiverChain C rk coins) r0 = (.ok ck, r1) := by
  unfold RatchetState.ensureReceiverChain; rw [mut_exec_bind, mut_exec_get]; dsimp only
  rw [mut_exec_bind, mut_exec_liftE, hf0]; exact hdh

private theorem mut_exec_consume_zero (rk : PublicKey) (ck ckAfter : ChainKey) (mt : MessageType)
    (r0 r1 : RatchetState) (hnck : ck.nextChainKey nvCrypto.F = .ok ckAfter)
    (hset : Mut.exec (RatchetState.setReceiverChainKey rk ckAfter) r0 = (.ok (), r1))
    (hctr : ck.index = 0#32) :
    Mut.exec (RatchetState.consumeMessageKey nvCrypto.F rk ck 0#32 mt) r0 =
      (.ok (ck.messageKeys nvCrypto.F), r1) := by
  rcases ck with ⟨k, i⟩; dsimp only at hctr; subst hctr
  unfold RatchetState.consumeMessageKey
  simp only [show ¬ ((0#32 : BitVec 32) < 0#32) from (fun h => nomatch h), ↓reduceIte,
    mut_exec_bind, mut_exec_get,
    show ¬ (r0.maxForwardJumps < (0#32 - 0#32 : BitVec 32).toNat) from (fun h => nomatch h),
    show Mut.exec (RatchetState.advanceChain nvCrypto.F rk 0#32 (0#32 - 0#32 : BitVec 32).toNat ⟨k, 0#32⟩) r0 =
      (.ok ⟨k, 0#32⟩, r0) from rfl, mut_exec_liftE, hnck, hset]
  rfl

/-! ## Step 3 (`pqRecvPrekeyModel` on Bob) and Step 4 (`pqSendModel` Whisper on Bob) -/

private theorem nv_acceptKeys :
    SignalPqxdh.Model.acceptKeys (modelPrims nvX nvW) (acceptInput nvW nvStB0.me nvKeysB nvM1) = some nvDk := by
  have hkem : (modelPrims nvX nvW).kemDecaps (vecU8 nvVec3168) (vecU8 nvVec1568) =
      some (vecU8 (List.Vector.replicate 32 1#8)) := by
    have hctb : ((vecU8 nvVec1568).length == SignalPqxdh.kyberCtLen) = true := by rw [vecU8_length]; rfl
    dsimp only [modelPrims, blockLevelPrims, nvW]; simp only [hctb, ↓reduceIte]
  have hxBne : ∀ a b, ((modelPrims nvX nvW).x25519 a b != List.replicate 32 0) = true := fun _ _ => rfl
  have hinp : acceptInput nvW nvStB0.me nvKeysB nvM1 =
      { ikBSk := vecU8 nvIdB.privateKey.bytes, ikBPk := vecU8 nvIdB.publicKey.bytes,
        spkBSk := vecU8 nvSpkB.privateKey.bytes, spkBPk := vecU8 nvSpkB.publicKey.bytes,
        opkBSk? := none, pqspkBSk := vecU8 nvVec3168, pqspkBPk := vecU8 nvVec1568,
        trustedPeer := true, replayOk := true, hdr := nvHdr } := by
    dsimp only [acceptInput, Option.map, nvKeysB, nvM1, nvIdB, nvSpkB, nvHdr]
    rw [nvVec1568_eq, nvVec3168_eq]
  have hcan2 : (modelPrims nvX nvW).isCanonical (vecU8 nvBaseA.publicKey.bytes) = true :=
    isCanonical_nv_pubKey (u8Vec 32 (toU8 (nvTapeA.toList.take 32)))
  rw [hinp]; unfold SignalPqxdh.Model.acceptKeys
  simp only [«guard», bind, Bind.bind, Option.bind, pure, Pure.pure, ↓reduceIte, nvHdr,
    vecU8_length, hcan2, hkem, hxBne,
    SignalPqxdh.dhOptNonZero, hkdfDerive96_nv]
  rfl

private def nvDec0 : PolyDecoder :=
  { ptsNeeded := 48, pts := List.replicate 16 SortedSetPt.new, isComplete := false }
private def nvDec1 : PolyDecoder :=
  { ptsNeeded := 48,
    pts := List.replicate 16 ((SortedSetPt.new.push { x := GF16.new 0, y := GF16.new 0 }).1),
    isComplete := false }

private def nvVnB : VersionNegotiationPB :=
  { authKey := HMAC.keyToBytes32 nvKey0, direction := 1#32, minVersion := 1#32,
    chainParams := some ChainParams.default.intoPb }
private def nvChB0 : Chain :=
  match chainFrom (spqrHkdfWith nvCrypto.F) none (some nvVnB) with | .ok c => c | .error _ => default
private def nvChB1Key : Chain × HwBytes := stepChainRecv0 (spqrHkdfWith nvCrypto.F) nvChB0

private def nvPbB1 : PqRatchetStatePB V1State :=
  { inner := some { innerState := some (.noHeaderReceived
      { uc := some { epoch := 1#64, auth := some nvAuth0.intoPb },
        receivingHdr := some (protoPolyDecoderToPb nvDec1.intoPb) }) },
    versionNegotiation := none, chain := some nvChB1Key.1.intoPb }
private def nvPqB1 : HwBytes := (spqrDeps nvCrypto.F nvMlKem).encodeState nvPbB1

private theorem nv_spqrRecv1_B : (pqxdhSpqrSession nvW).recv nvPqB0 nvPqMsg1 = .ok (nvPqB1, nvSalt1) ∧
    (pqxdhSpqrSession nvW).recvPanics nvPqB0 nvPqMsg1 = false := by
  let D := spqrDeps nvCrypto.F nvMlKem
  let pb0B : D.V1StatePB := { innerState := some (.noHeaderReceived
    { uc := some { epoch := 1#64, auth := some nvAuth0.intoPb },
      receivingHdr := some (protoPolyDecoderToPb nvDec0.intoPb) }) }
  let st0B : D.States := .noHeaderReceived
    { uc := { epoch := 1#64, auth := (spqrAuthApi nvCrypto.F).from_pb nvAuth0.intoPb }, receiving_hdr := nvDec0 }
  let st1B : D.States := .noHeaderReceived
    { uc := { epoch := 1#64, auth := (spqrAuthApi nvCrypto.F).from_pb nvAuth0.intoPb }, receiving_hdr := nvDec1 }
  have hchRecv : nvChB0.recvKey (spqrHkdfWith nvCrypto.F) (1#64 - 1#64) nvChA1Key.2.1 =
      .ok (nvChB1Key.1, nvChB1Key.2) :=
    chain_recvKey_zero_one _ nvChB0 _ _ rfl rfl rfl rfl rfl
  exact spqr_recv_v1_ok nvPqB0 nvPqMsg1 (0x01#8 :: 0x00#8 :: List.replicate 32 0#8) nvChA1Key.2.1
    pb0B none nvVnB { epoch := 1#64, payload := .hdr nvChunk0 } st0B st1B nvChB0 nvChB1Key.1 nvChB1Key.2 nvSalt1
    rfl rfl rfl rfl rfl rfl rfl hchRecv rfl rfl

private def nvEphB : KeyPair := KeyPair.generate nvW.C 8#256
private def nvPB : BitVec 256 × BitVec 256 := Ratchet.rootKdf nvCrypto.F nvPA.1 (List.replicate 32 1#8)
private def nvSB0 : SessionState HwBytes :=
  initializeRecipientSession (pqxdhSpqrSession nvW) ⟨nvIdB.publicKey⟩ ⟨nvIdA.publicKey⟩ nvSpkB nvKey0 nvKey0 nvKey0
private def nvRatchetB0 : RatchetState :=
  { rootKey := nvKey0, senderChain := some ⟨nvSpkB, ⟨nvKey0, 0#32⟩⟩, receiverChains := [],
    previousCounter := 0#32, maxForwardJumps := maxForwardJumps }
private def nvRatchetB1 : RatchetState :=
  { rootKey := nvPB.1, senderChain := some ⟨nvEphB, ⟨nvPB.2, 0#32⟩⟩,
    receiverChains := [⟨nvEphA.publicKey, some ⟨HKDF.bytesToKey32 (Ratchet.chainHmac nvCrypto.F nvPA.2
      Ratchet.chainKeySeed), 1#32⟩, []⟩],
    previousCounter := 0#32, maxForwardJumps := maxForwardJumps }
private def nvSB1 : SessionState HwBytes :=
  { nvSB0 with
    rootKey := nvRatchetB1.rootKey, previousCounter := nvRatchetB1.previousCounter,
    senderChain := nvRatchetB1.senderChain, receiverChains := nvRatchetB1.receiverChains,
    pqRatchetState := nvPqB1, pendingPreKey := false }
private def nvXB : RecordExtras := responderRecordExtras nvStB0.me nvM1
private def nvStB1 : PqParty :=
  { party := .B, me := nvStB0.me, peerId := some ⟨nvIdA.publicKey⟩,
    session := some (nvXB, ⟨.B, nvSB1, 1, [1]⟩), signed := nvStB0.signed,
    oneTime := [], kyberOneTime := [(2#32, none)], kyberLastResort := [] }

private theorem nv_step3_recvB : pqRecvPrekeyModel nvX nvW nvStB0 nvM1 8#256 = some (some (nvStB1, nvPt1)) := by
  have htf : SignalMessage.tryFrom protoSignalCodec nvM1.inner = .ok nvInnerMsg1 :=
    tryFrom_protoSignalCodec_new_nv nvMk1.macKey ((pqxdhSessionParams nvW).sendAddrs .A)
      nvEphA.publicKey 0#32 0#32 (aesCbcEncrypt nvCrypto.E nvMk1.cipherKey nvMk1.iv nvPt1)
      ⟨nvIdA.publicKey⟩ ⟨nvIdB.publicKey⟩ nvPqMsg1
      (by have : (aesCbcEncrypt nvCrypto.E nvMk1.cipherKey nvMk1.iv nvPt1).length = 16 := rfl; omega)
      (by have : nvPqMsg1.length = 37 := rfl; omega) (addrsE_len_lt _ .A .B)
  have hdec : SessionState.tryDecryptFromRecord nvW.C (pqxdhSpqrSession nvW)
      ((pqxdhSessionParams nvW).expectedAddrs .B) nvInnerMsg1 .preKey 8#256 nvSB0 = (.ok nvPt1, nvSB1) := by
    unfold SessionState.tryDecryptFromRecord
    simp only [show ¬ (nvSB0.version.toNat ≠ nvInnerMsg1.messageVersion.toNat) from fun h => h rfl, ↓reduceIte]
    let rMidB : RatchetState :=
      { rootKey := nvPB.1, senderChain := some ⟨nvEphB, ⟨nvPB.2, 0#32⟩⟩,
        receiverChains := [⟨nvEphA.publicKey, some ⟨nvPA.2, 0#32⟩, []⟩],
        previousCounter := 0#32, maxForwardJumps := maxForwardJumps }
    let ckAfterB : ChainKey := ⟨HKDF.bytesToKey32 (Ratchet.chainHmac nvCrypto.F nvPA.2 Ratchet.chainKeySeed), 1#32⟩
    have hidxB : rMidB.findReceiverChainIndex nvEphA.publicKey = some 0 := rfl
    have hsetB : Mut.exec (RatchetState.setReceiverChainKey nvEphA.publicKey ckAfterB) rMidB =
        (.ok (), nvRatchetB1) := by
      unfold RatchetState.setReceiverChainKey; rw [mut_exec_bind, mut_exec_get]; dsimp only; rw [hidxB]; rfl
    have hmacB : nvInnerMsg1.verifyMacWithAddresses nvCrypto.F
        ((pqxdhSessionParams nvW).expectedAddrs .B) ⟨nvIdA.publicKey⟩ ⟨nvIdB.publicKey⟩ nvMk1.macKey = true :=
      verifyMacWithAddresses_new_nv _ _ _ _ _ _ _ _ _ _ (by
        rw [show ((pqxdhSessionParams nvW).expectedAddrs .B) = ((pqxdhSessionParams nvW).sendAddrs .A) from rfl]
        cases ((pqxdhSessionParams nvW).sendAddrs .A) <;> simp [LibsignalAead.addressCheckPasses])
    have hwsB := mut_exec_tryDecryptWithState_ok nvW.C (pqxdhSpqrSession nvW)
      ((pqxdhSessionParams nvW).expectedAddrs .B) nvInnerMsg1 .preKey 8#256 nvSB0
      { nvSB0 with receiverChains := [], pqRatchetState := [] } _ _ nvPt1 rfl
      (mut_exec_decrypt_ok nvW.C (pqxdhSpqrSession nvW) ((pqxdhSessionParams nvW).expectedAddrs .B)
        nvInnerMsg1 .preKey 8#256 nvRatchetB0 rMidB nvRatchetB1 nvPqB0 nvPqB1
        ⟨nvIdB.publicKey⟩ ⟨nvIdA.publicKey⟩ ⟨nvPA.2, 0#32⟩
        (ChainKey.messageKeys nvCrypto.F ⟨nvPA.2, 0#32⟩) nvSalt1 nvMk1 nvPt1
        (mut_exec_ensure_miss _ _ _ _ _ _ rfl rfl)
        (mut_exec_consume_zero _ _ _ _ _ _ rfl hsetB rfl)
        nv_spqrRecv1_B.2 nv_spqrRecv1_B.1 rfl hmacB rfl)
    conv => lhs; rw [hwsB]
    rfl
  unfold pqRecvPrekeyModel; rw [htf]; dsimp only
  rw [show nvStB0.trusts ⟨⟨nvM1.idPub⟩⟩ = true from rfl]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    show preKeysNamedBy nvStB0 nvM1 = some nvKeysB from rfl, show nvStB0.session = none from rfl]
  unfold recvPrekeyState; rw [htf]
  simp only [show ¬ (nvM1.spkId ≠ nvKeysB.spkId ∨ nvM1.kpkId ≠ nvKeysB.kpkId) by rintro (h | h) <;> exact h rfl,
    ↓reduceIte, nv_acceptKeys]
  rw [show nvStB0.party = .B from rfl,
    show initializeRecipientSession (pqxdhSpqrSession nvW) ⟨(keyPairOf nvW.C nvStB0.me.idPriv).publicKey⟩
      ⟨⟨nvM1.idPub⟩⟩ (keyPairOf nvW.C nvKeysB.spkPriv) (HKDF.bytesToKey32 (ofU8 nvDk.rootKey))
      (HKDF.bytesToKey32 (ofU8 nvDk.chainKey)) (HKDF.bytesToKey32 (ofU8 nvDk.pqrKey)) = nvSB0 from rfl,
    hdec]
  dsimp only
  rw [show markKyberUsed nvStB0 nvM1 = some { nvStB0 with kyberOneTime := [(2#32, none)] } from rfl]
  rfl

private def nvSpqrSend2Res : HwBytes × Option (List.Vector (BitVec 8) 32) × HwBytes :=
  match (pqxdhSpqrSession nvW).send nvPqB1 nvCoins64B with | some r => r | none => ([], none, [])
private def nvSalt2 : Option (List.Vector (BitVec 8) 32) := nvSpqrSend2Res.2.1
private def nvPqMsg2 : HwBytes := nvSpqrSend2Res.2.2
private def nvMk2 : MessageKeys :=
  ((⟨nvPB.2, 0#32⟩ : ChainKey).messageKeys nvCrypto.F).generateKeys nvCrypto.F nvSalt2
private def nvInnerMsg2 : SignalMessage :=
  SignalMessage.new nvCrypto.F protoSignalCodec currentVersion nvMk2.macKey none nvEphB.publicKey 0#32 0#32
    (aesCbcEncrypt nvCrypto.E nvMk2.cipherKey nvMk2.iv nvPt2) ⟨nvIdB.publicKey⟩ ⟨nvIdA.publicKey⟩ nvPqMsg2
private def nvBody2 : HwBytes := nvInnerMsg2.serialized
private def nvWire2 : HwBytes := wireWhisper :: nvBody2
private def nvSB2 : SessionState HwBytes :=
  match SessionState.messageEncrypt nvW.C protoSignalCodec (pqxdhSpqrSession nvW)
      ((pqxdhSessionParams nvW).sendAddrs .B) nvPt2 nvCoins64B nvSB1 with
  | (.ok _, s) => s | (.error _, s) => s
private def nvStB2 : PqParty :=
  { nvStB1 with peerId := some ⟨nvIdA.publicKey⟩, session := some (nvXB, ⟨.B, nvSB2, 1, [1]⟩) }

private theorem nv_step4_sendB : pqSendModel nvW nvStB1 nvPt2 nvCoins64B = some (some (nvStB2, nvWire2)) := rfl

/-! ## Protobuf State Decode for `nvPqA1` (Without Unfolding Large ML-KEM Vectors) -/

section SpqrProtoDecode

open CryptoVerification.LibsignalSpqrV1.Proto (DecodeErr WireType checkWireType decodeKey
  decodeTopLevelMessage decodeVarint encodeBytesField encodeBytesUncond encodeKey encodeMessage
  encodeOptMessage encodeUint64Field encodeVarint mergeBytes mergeFieldsLoop mergeMessage
  mergeOptMessage mergeTopLevelMessage takeExact)

private theorem takeExact_append : ∀ (xs ys : HwBytes), takeExact xs.length (xs ++ ys) = .ok (xs, ys)
  | [], _ => rfl
  | _ :: xs, ys => by simp [takeExact, takeExact_append xs ys, Bind.bind, Except.bind]

private theorem mergeBytes_nv {b0 b1 : BitVec 8} {n : BitVec 64} {bs : HwBytes} (after : HwBytes)
    (hvar : decodeVarint (b0 :: b1 :: (bs ++ after)) = .ok (n, bs ++ after)) (hlen : n.toNat = bs.length) :
    mergeBytes .lengthDelimited (b0 :: b1 :: (bs ++ after)) = .ok (bs, after) := by
  unfold mergeBytes checkWireType; rw [hvar]; dsimp only [Bind.bind, Except.bind]
  rw [hlen]; exact takeExact_append bs after

private theorem mergeMessage_of_len {M : Type}
    (mergeField : M → BitVec 32 → WireType → HwBytes → Nat → Except DecodeErr (M × HwBytes))
    (m m' : M) (n : Nat) (sub after : HwBytes) (depth' : Nat) (hlen : sub.length = n)
    (hvar : decodeVarint (encodeVarint (BitVec.ofNat 64 n) ++ (sub ++ after)) = .ok (BitVec.ofNat 64 n, sub ++ after))
    (hn : (BitVec.ofNat 64 n).toNat = n) (hloop : mergeFieldsLoop mergeField n m sub depth' = .ok m') :
    mergeMessage mergeField .lengthDelimited m (encodeVarint (BitVec.ofNat 64 n) ++ (sub ++ after)) (depth' + 1) =
      .ok (m', after) := by
  unfold mergeMessage checkWireType
  simp only [show (WireType.lengthDelimited != WireType.lengthDelimited) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
  rw [hvar]; dsimp only; rw [hn, ← hlen, takeExact_append]; dsimp only; rw [hlen, hloop]

private theorem mergeFieldsLoop_step {M : Type}
    (mergeField : M → BitVec 32 → WireType → HwBytes → Nat → Except DecodeErr (M × HwBytes))
    (fuel : Nat) (m m1 m2 : M) (tag : BitVec 32) (wt : WireType) (bs rest tail : HwBytes)
    (depth : Nat) (hk : decodeKey bs = .ok ((tag, wt), rest))
    (hm : mergeField m tag wt rest depth = .ok (m1, tail))
    (hnext : mergeFieldsLoop mergeField fuel m1 tail depth = .ok m2) :
    mergeFieldsLoop mergeField (fuel + 1) m bs depth = .ok m2 := by
  cases bs with
  | nil => cases hk
  | cons _ _ =>
    unfold mergeFieldsLoop; dsimp only [Bind.bind, Except.bind]; rw [hk]; dsimp only
    rw [hm]; exact hnext

private theorem mergeFieldsLoop_step_nil {M : Type}
    (mergeField : M → BitVec 32 → WireType → HwBytes → Nat → Except DecodeErr (M × HwBytes))
    (fuel : Nat) (m m' : M) (tag : BitVec 32) (wt : WireType) (bs rest : HwBytes) (depth : Nat)
    (hk : decodeKey bs = .ok ((tag, wt), rest)) (hm : mergeField m tag wt rest depth = .ok (m', [])) :
    mergeFieldsLoop mergeField (fuel + 1) m bs depth = .ok m' :=
  mergeFieldsLoop_step mergeField fuel m m' m' tag wt bs rest [] depth hk hm (by unfold mergeFieldsLoop; rfl)

private def nvPeBody : HwBytes :=
  let raw := PolynomialEncoder.encodeRaw nvPePb
  encodeVarint (BitVec.ofNat 64 raw.length) ++ raw
private def nvPeRaw : HwBytes := 0x12#8 :: nvPeBody
private def nvUcLen : Nat := (encodeUint64Field 1#32 1#64).length +
  (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 (some nvAuth0.intoPb)).length + (3 + 1152 + 3 + 2400)
private def nvKsLen : Nat :=
  1 + (encodeVarint (BitVec.ofNat 64 nvUcLen)).length + nvUcLen + (1 + nvPeBody.length)
private def nvV1Len : Nat := 1 + (encodeVarint (BitVec.ofNat 64 nvKsLen)).length + nvKsLen

private theorem nvUcRaw_eq : V1State.Unchunked.HeaderSent.encodeRaw nvUcPb =
    encodeUint64Field 1#32 1#64 ++
    (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 (some nvAuth0.intoPb) ++
      (0x1a#8 :: 0x80#8 :: 0x09#8 :: (nvEk1152 ++ (0x22#8 :: 0xe0#8 :: 0x12#8 :: nvDk2400)))) := by
  have hek : encodeBytesField 3#32 nvEk1152 = [0x1a#8, 0x80#8, 0x09#8] ++ nvEk1152 := by
    simp only [encodeBytesField, nvEk1152_isEmpty, Bool.false_eq_true, ↓reduceIte, encodeBytesUncond, nvEk1152_len]; rfl
  have hdk : encodeBytesField 4#32 nvDk2400 = [0x22#8, 0xe0#8, 0x12#8] ++ nvDk2400 := by
    simp only [encodeBytesField, nvDk2400_isEmpty, Bool.false_eq_true, ↓reduceIte, encodeBytesUncond, nvDk2400_len]; rfl
  simp only [V1State.Unchunked.HeaderSent.encodeRaw, nvUcPb, hek, hdk, List.append_assoc, List.cons_append, List.nil_append]

private theorem nvUcLen_eq : (V1State.Unchunked.HeaderSent.encodeRaw nvUcPb).length = nvUcLen := by
  rw [nvUcRaw_eq]; simp only [List.length_append, List.length_cons, nvEk1152_len, nvDk2400_len, nvUcLen]; omega

private theorem nvKsRaw_eq : V1State.Chunked.KeysSampled.encodeRaw nvKsPb =
    0x0a#8 :: (encodeVarint (BitVec.ofNat 64 nvUcLen) ++ (V1State.Unchunked.HeaderSent.encodeRaw nvUcPb ++ nvPeRaw)) := by
  simp only [V1State.Chunked.KeysSampled.encodeRaw, nvKsPb, encodeOptMessage, encodeMessage,
    nvUcLen_eq, nvPeRaw, nvPeBody]; rfl

private theorem nvKsLen_eq : (V1State.Chunked.KeysSampled.encodeRaw nvKsPb).length = nvKsLen := by
  rw [nvKsRaw_eq]; simp only [List.length_cons, List.length_append, nvUcLen_eq, nvPeRaw, nvKsLen]; omega

private theorem nvV1Raw_eq : V1State.encodeRaw nvV1Pb =
    0x12#8 :: (encodeVarint (BitVec.ofNat 64 nvKsLen) ++ (V1State.Chunked.KeysSampled.encodeRaw nvKsPb ++ [])) := by
  rw [List.append_nil]
  simp only [V1State.encodeRaw, nvV1Pb, V1State.InnerState.encode, encodeMessage, nvKsLen_eq]; rfl

private theorem nvV1Len_eq : (V1State.encodeRaw nvV1Pb).length = nvV1Len := by
  rw [nvV1Raw_eq, List.append_nil]; simp only [List.length_cons, List.length_append, nvKsLen_eq, nvV1Len]; omega

private theorem nvPqA1_raw_eq : nvPqA1 =
    (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 (some nvVnA) ++
      encodeOptMessage ChainPB.encodeRaw 2#32 (some nvChA1Key.1.intoPb)) ++
    (0x1a#8 :: (encodeVarint (BitVec.ofNat 64 nvV1Len) ++ (V1State.encodeRaw nvV1Pb ++ []))) := by
  change CryptoVerification.LibsignalSpqrV1.Proto.encodeState (pbToPqRatchetState nvPbA1) = _
  dsimp only [nvPbA1, CryptoVerification.LibsignalSpqrV1.Proto.encodeState, pbToPqRatchetState, Option.map,
    PqRatchetState.encode, PqRatchetState.encodeRaw, PqRatchetState.Inner.encode, encodeMessage]
  rw [show encodeKey 3#32 .lengthDelimited = [0x1a#8] from rfl, nvV1Len_eq]
  simp only [List.append_nil, List.nil_append, List.cons_append, List.append_assoc]

private theorem nvPqA1_len_lt : nvPqA1.length < 20000 := by
  rw [nvPqA1_raw_eq]; simp only [List.length_append, List.length_cons, List.length_nil, nvV1Len_eq]; decide

private theorem nv_decode_nvPbA1 : decodeState (spqrDeps nvCrypto.F nvMlKem) nvPqA1 = .ok nvPbA1 := by
  have hUcLoop : mergeFieldsLoop V1State.Unchunked.HeaderSent.mergeField nvUcLen default
      (V1State.Unchunked.HeaderSent.encodeRaw nvUcPb) 97 = .ok nvUcPb := by
    obtain ⟨fu, hfu⟩ : ∃ fu, nvUcLen = fu + 4 := ⟨nvUcLen - 4, by dsimp [nvUcLen]; omega⟩
    rw [hfu, nvUcRaw_eq]
    have h12 : ∀ rest, mergeFieldsLoop V1State.Unchunked.HeaderSent.mergeField (fu + 4) default
        (encodeUint64Field 1#32 1#64 ++
          (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 (some nvAuth0.intoPb) ++ rest)) 97 =
        mergeFieldsLoop V1State.Unchunked.HeaderSent.mergeField (fu + 2)
          { epoch := 1#64, auth := some nvAuth0.intoPb, ek := [], dk := [] } rest 97 := fun _ => rfl
    rw [h12]
    refine mergeFieldsLoop_step _ (fu + 1) _ _ nvUcPb 3#32 .lengthDelimited _ _ _ 97 rfl (by
      dsimp only [Bind.bind, Except.bind, V1State.Unchunked.HeaderSent.mergeField]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
        mergeBytes_nv (n := 1152#64) _ rfl nvEk1152_len.symm]) ?_
    exact mergeFieldsLoop_step_nil _ fu _ nvUcPb 4#32 .lengthDelimited _ _ 97 rfl (by
      dsimp only [Bind.bind, Except.bind, V1State.Unchunked.HeaderSent.mergeField]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left (by decide),
        show 0xe0#8 :: 0x12#8 :: nvDk2400 = 0xe0#8 :: 0x12#8 :: (nvDk2400 ++ []) by rw [List.append_nil],
        mergeBytes_nv (n := 2400#64) [] rfl nvDk2400_len.symm]; rfl)
  have hKsLoop : mergeFieldsLoop V1State.Chunked.KeysSampled.mergeField nvKsLen default
      (V1State.Chunked.KeysSampled.encodeRaw nvKsPb) 98 = .ok nvKsPb := by
    obtain ⟨f2, hf2⟩ : ∃ f2, nvKsLen = f2 + 2 := ⟨nvKsLen - 2, by dsimp [nvKsLen, nvUcLen]; omega⟩
    rw [hf2, nvKsRaw_eq, show (default : V1State.Chunked.KeysSampled) = { uc := none, sendingHdr := none } from rfl]
    refine mergeFieldsLoop_step _ (f2 + 1) _ _ nvKsPb 1#32 .lengthDelimited _ _ nvPeRaw 98 rfl (by
      dsimp only [Bind.bind, Except.bind, Option.getD, V1State.Chunked.KeysSampled.mergeField, mergeOptMessage]
      rw [ite_eq_left (by decide),
        mergeMessage_of_len V1State.Unchunked.HeaderSent.mergeField default nvUcPb nvUcLen _ nvPeRaw 97
          nvUcLen_eq rfl rfl hUcLoop]) ?_
    exact mergeFieldsLoop_step_nil _ f2 _ nvKsPb 2#32 .lengthDelimited nvPeRaw nvPeBody 98 rfl (by
      dsimp only [Bind.bind, Except.bind, V1State.Chunked.KeysSampled.mergeField]
      rw [ite_eq_right (by decide), ite_eq_left (by decide),
        show mergeOptMessage PolynomialEncoder.mergeField .lengthDelimited none nvPeBody 98 =
          .ok (some nvPePb, []) from rfl]; rfl)
  have hV1Loop : mergeFieldsLoop V1State.mergeField nvV1Len default (V1State.encodeRaw nvV1Pb) 99 = .ok nvV1Pb := by
    obtain ⟨f1, hf1⟩ : ∃ f1, nvV1Len = f1 + 1 := ⟨nvV1Len - 1, by dsimp [nvV1Len, nvKsLen, nvUcLen]; omega⟩
    rw [hf1, nvV1Raw_eq]
    exact mergeFieldsLoop_step_nil _ f1 default nvV1Pb 2#32 .lengthDelimited _ _ 99 rfl (by
      dsimp only [Bind.bind, Except.bind, V1State.mergeField, V1State.InnerState.merge]
      rw [show (default : V1State).innerState = none from rfl,
        ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
        mergeMessage_of_len V1State.Chunked.KeysSampled.mergeField default nvKsPb nvKsLen _ [] 98
          nvKsLen_eq rfl rfl hKsLoop]; rfl)
  let vnChRaw := encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 (some nvVnA) ++
    encodeOptMessage ChainPB.encodeRaw 2#32 (some nvChA1Key.1.intoPb)
  let innerRaw := 0x1a#8 :: (encodeVarint (BitVec.ofNat 64 nvV1Len) ++ (V1State.encodeRaw nvV1Pb ++ []))
  have hOuterLoop : mergeFieldsLoop PqRatchetState.mergeField (vnChRaw ++ innerRaw).length default (vnChRaw ++ innerRaw) 100 =
      .ok { versionNegotiation := some nvVnA, chain := some nvChA1Key.1.intoPb, inner := some (.v1 nvV1Pb) } := by
    obtain ⟨f3, hf3⟩ : ∃ f3, (vnChRaw ++ innerRaw).length = f3 + 3 :=
      ⟨(vnChRaw ++ innerRaw).length - 3, by
        dsimp only [innerRaw]; simp only [List.length_append, List.length_cons, nvV1Len_eq]
        dsimp only [nvV1Len, nvKsLen, nvUcLen]; omega⟩
    rw [hf3]
    have hVnCh : ∀ rest, mergeFieldsLoop PqRatchetState.mergeField (f3 + 3) default (vnChRaw ++ rest) 100 =
        mergeFieldsLoop PqRatchetState.mergeField (f3 + 1)
          { versionNegotiation := some nvVnA, chain := some nvChA1Key.1.intoPb, inner := none } rest 100 := fun _ => rfl
    rw [hVnCh]
    exact mergeFieldsLoop_step_nil _ f3 _ _ 3#32 .lengthDelimited innerRaw _ 100 rfl (by
      dsimp only [Bind.bind, Except.bind, PqRatchetState.mergeField, PqRatchetState.Inner.merge]
      rw [ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left (by decide), ite_eq_left (by decide),
        mergeMessage_of_len V1State.mergeField default nvV1Pb nvV1Len _ [] 99 nvV1Len_eq rfl rfl hV1Loop])
  unfold decodeState; rw [show nvPqA1.isEmpty = false by rw [nvPqA1_raw_eq]; rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [spqrDeps, CryptoVerification.LibsignalSpqrV1.Proto.decodeState, PqRatchetState.decode,
    decodeTopLevelMessage, mergeTopLevelMessage, CryptoVerification.LibsignalSpqrV1.Proto.RECURSION_LIMIT]
  conv => lhs; rw [nvPqA1_raw_eq, hOuterLoop]
  rfl

end SpqrProtoDecode

/-! ## Step 5 (`pqRecvWhisperModel` on Alice) and 5-Step Roundtrip Witness -/

private def nvChA1FromPb : Chain :=
  match Chain.fromPb nvChA1Key.1.intoPb with | .ok c => c | .error _ => default
private def nvChA2Key : Chain × HwBytes := stepChainRecv0 (spqrHkdfWith nvCrypto.F) nvChA1FromPb
private def nvPbA2 : PqRatchetStatePB V1State :=
  { nvPbA1 with versionNegotiation := none, chain := some nvChA2Key.1.intoPb }
private def nvPqA2 : HwBytes := (spqrDeps nvCrypto.F nvMlKem).encodeState nvPbA2

private theorem nvPqA2_ne_nil : nvPqA2 ≠ [] := fun h => by
  have hhead : nvPqA2.head? = some 0x12#8 := rfl; rw [h] at hhead; cases hhead

private theorem nv_spqrRecv2 : (pqxdhSpqrSession nvW).recv nvPqA1 nvPqMsg2 = .ok (nvPqA2, nvSalt2) ∧
    (pqxdhSpqrSession nvW).recvPanics nvPqA1 nvPqMsg2 = false := by
  let D := spqrDeps nvCrypto.F nvMlKem
  let stSampledA1 : D.States := .keysSampled
    { uc := {
        epoch := 1#64, auth := (spqrAuthApi nvCrypto.F).from_pb nvAuth0.intoPb,
        ek := nvEk1152, dk := nvDk2400 },
      sending_hdr := nvPe1Chunk.1 }
  have hfromPb : D.statesFromPb nvV1Pb = .ok stSampledA1 := by
    dsimp only [D, spqrDeps, CryptoVerification.LibsignalSpqrV1.liftStatesResult,
      CryptoVerification.LibsignalSpqrV1.States.from_pb,
      CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
      CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb,
      CryptoVerification.LibsignalSpqrV1.encoderFromPbStateDecode,
      Functor.map, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure,
      nvV1Pb, nvKsPb, nvUcPb, nvPePb, stSampledA1]
    simp only [nvDk2400_len, nvEk1152_len, CryptoVerification.LibsignalSpqrV1.DECAPSULATION_KEY_SIZE,
      CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      show spqrPolyApi.encoder_from_pb (protoPolyEncoderToPb nvPe1Chunk.1.intoPb) = .ok (.ok nvPe1Chunk.1) from rfl]
    rfl
  have hchRecv : nvChA1FromPb.recvKey (spqrHkdfWith nvCrypto.F) (1#64 - 1#64) 1#32 =
      .ok (nvChA2Key.1, nvChA2Key.2) :=
    chain_recvKey_zero_one _ nvChA1FromPb _ _ rfl rfl rfl rfl rfl
  exact spqr_recv_v1_ok nvPqA1 nvPqMsg2 [0#8] 1#32 nvV1Pb (some nvChA1Key.1.intoPb) nvVnA
    { epoch := 1#64, payload := .none } stSampledA1 stSampledA1 nvChA1FromPb nvChA2Key.1 nvChA2Key.2 nvSalt2
    rfl nv_decode_nvPbA1 rfl rfl hfromPb rfl rfl hchRecv rfl rfl

private theorem nv_step5_recvA : ∃ sA2, pqRecvWhisperModel nvW nvStA2 nvBody2 9#256 =
    some (some ({ nvStA2 with
      peerId := some ⟨nvIdB.publicKey⟩,
      session := some (nvXA, ⟨.A, sA2, 0, [0]⟩) }, nvPt2)) ∧ sA2.pqRatchetState = nvPqA2 := by
  have htf : SignalMessage.tryFrom protoSignalCodec nvBody2 = .ok nvInnerMsg2 :=
    tryFrom_protoSignalCodec_new_nv nvMk2.macKey none nvEphB.publicKey 0#32 0#32
      (aesCbcEncrypt nvCrypto.E nvMk2.cipherKey nvMk2.iv nvPt2) ⟨nvIdB.publicKey⟩ ⟨nvIdA.publicKey⟩ nvPqMsg2
      (by have : (aesCbcEncrypt nvCrypto.E nvMk2.cipherKey nvMk2.iv nvPt2).length = 16 := rfl; omega)
      (by have : nvPqMsg2.length = 4 := rfl; omega) (fun _ h => nomatch h)
  let sBase : SessionState HwBytes :=
    (((SessionState.new currentVersion ⟨nvIdA.publicKey⟩ ⟨nvIdB.publicKey⟩ nvPA.1
        []).addReceiverChain ⟨nvSpkB.publicKey.bytes⟩ ⟨nvKey0, 0#32⟩).setSenderChain
      nvEphA ⟨HKDF.bytesToKey32 (Ratchet.chainHmac nvCrypto.F nvPA.2 Ratchet.chainKeySeed), 1#32⟩
    ).setUnacknowledgedPreKeyMessage
  let rState0 : RatchetState :=
    match (Mut.exec SessionState.takeRatchetState sBase).1 with | .ok r => r | .error _ => ⟨0, none, [], 0, 0⟩
  let newSenderKeyA : KeyPair := KeyPair.generate nvW.C 9#256
  let nvPA2 : BitVec 256 × BitVec 256 := Ratchet.rootKdf nvCrypto.F nvPB.1 (List.replicate 32 1#8)
  let ckAfter : ChainKey := ⟨HKDF.bytesToKey32 (Ratchet.chainHmac nvCrypto.F nvPB.2 Ratchet.chainKeySeed), 1#32⟩
  let rStateDh : RatchetState :=
    { rootKey := nvPA2.1, senderChain := some ⟨newSenderKeyA, ⟨nvPA2.2, 0#32⟩⟩,
      receiverChains := [⟨⟨nvSpkB.publicKey.bytes⟩, some ⟨nvKey0, 0#32⟩, []⟩,
        ⟨nvEphB.publicKey, some ⟨nvPB.2, 0#32⟩, []⟩],
      previousCounter := 0#32, maxForwardJumps := maxForwardJumps }
  let rState1 : RatchetState :=
    { rStateDh with receiverChains := [⟨⟨nvSpkB.publicKey.bytes⟩, some ⟨nvKey0, 0#32⟩, []⟩,
      ⟨nvEphB.publicKey, some ckAfter, []⟩] }
  have hne : (⟨nvSpkB.publicKey.bytes⟩ == nvEphB.publicKey) = false := by decide
  have hfind0 : rState0.findReceiverChainKey nvInnerMsg2.senderRatchetKey = .ok none := by
    rw [show nvInnerMsg2.senderRatchetKey = nvEphB.publicKey from rfl]
    unfold RatchetState.findReceiverChainKey
    rw [show rState0.findReceiverChainIndex nvEphB.publicKey = none by
      change List.findIdx? (fun (c : ReceiverChain) => c.senderRatchetKey == nvEphB.publicKey)
        [⟨⟨nvSpkB.publicKey.bytes⟩, some ⟨nvKey0, 0#32⟩, []⟩] = none
      dsimp only [List.findIdx?, List.findIdx?.go]; simp only [hne, Bool.false_eq_true, ↓reduceIte]]
  have hidx1 : rStateDh.findReceiverChainIndex nvEphB.publicKey = some 1 := by
    change List.findIdx? (fun (c : ReceiverChain) => c.senderRatchetKey == nvEphB.publicKey) _ = some 1
    dsimp only [rStateDh, List.findIdx?, List.findIdx?.go]; simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  have hset1 : Mut.exec (RatchetState.setReceiverChainKey nvEphB.publicKey ckAfter) rStateDh = (.ok (), rState1) := by
    unfold RatchetState.setReceiverChainKey; rw [mut_exec_bind, mut_exec_get]; dsimp only; rw [hidx1]; rfl
  let sEmpty : SessionState HwBytes := { sBase with receiverChains := [], pqRatchetState := [] }
  let sRestored : SessionState HwBytes :=
    { sEmpty with
      rootKey := rState1.rootKey, previousCounter := rState1.previousCounter,
      senderChain := rState1.senderChain, receiverChains := rState1.receiverChains,
      pqRatchetState := nvPqA2, pendingPreKey := false }
  refine ⟨sRestored, ?_, rfl⟩
  unfold pqRecvWhisperModel; dsimp only [nvStA2]; rw [htf]
  unfold pqxdhSessionDecryptModel SessionState.tryDecryptFromRecord
  simp only [show ¬ (nvSA1.version.toNat ≠ nvInnerMsg2.messageVersion.toNat) from fun h => h rfl, ↓reduceIte]
  rw [mut_exec_tryDecryptWithState_ok nvW.C (pqxdhSpqrSession nvW) ((pqxdhSessionParams nvW).expectedAddrs .A)
    nvInnerMsg2 .whisper 9#256 nvSA1 sEmpty _ _ nvPt2 rfl
    (mut_exec_decrypt_ok nvW.C (pqxdhSpqrSession nvW) ((pqxdhSessionParams nvW).expectedAddrs .A)
      nvInnerMsg2 .whisper 9#256 rState0 rStateDh rState1 nvPqA1 nvPqA2
      ⟨nvIdA.publicKey⟩ ⟨nvIdB.publicKey⟩ ⟨nvPB.2, 0#32⟩
      (ChainKey.messageKeys nvCrypto.F ⟨nvPB.2, 0#32⟩) nvSalt2 nvMk2 nvPt2
      (mut_exec_ensure_miss _ _ _ _ _ _ hfind0 rfl)
      (mut_exec_consume_zero _ _ _ _ _ _ rfl hset1 rfl)
      nv_spqrRecv2.2 nv_spqrRecv2.1 rfl (verifyMacWithAddresses_new_nv _ _ _ _ _ _ _ _ _ _ rfl) rfl)]
  dsimp only
  change (match sRestored.remoteIdentity with | none => some none | some k => if !nvStA2.trusts k then some none else _) = _
  rw [show sRestored.remoteIdentity = some ⟨nvIdB.publicKey⟩ from rfl]; dsimp only
  rw [show nvStA2.trusts ⟨nvIdB.publicKey⟩ = true from rfl]; rfl

/-! ## `PqModelPost` Satisfiability Witness on Accepted SPQR-ON Whisper Receive -/

private theorem encodeRecord_some_length_le_fileCap (s : Session HwBytes)
    (hrc_len : s.state.receiverChains.length ≤ 5)
    (hrc_mk : ∀ rc ∈ s.state.receiverChains, rc.messageKeys.length ≤ maxMessageKeys ∧
      ∀ mkg ∈ rc.messageKeys, mkg.seed.length = 32)
    (halice : s.aliceBaseKey.length ≤ 20000)
    (hkyber : match s.pendingKyberPreKey with | none => True | some pkp => pkp.ciphertext.length ≤ 20000)
    (hpq : s.state.pqRatchetState.length < 20000) :
    (Record.encodeRecord ⟨some s⟩).length ≤ fileCapBytes := by
  open Symbolic.Swarm.CREF.TR.Pure Symbolic.Swarm.CREF.CliPure.TR.Pure in
  have hmsg : ∀ {α : Type} (tag : Nat) (f : α → HwBytes) (o : Option α) (B : Nat),
      (∀ a, o = some a → (f a).length ≤ B) → (Record.msgField tag (o.map f)).length ≤ B + 20 := by
    intro α tag f o B hB; rcases o with _ | a
    · simp [Record.msgField]
    · have := lenField_length_le tag (f a); have := hB a rfl; simp only [Option.map_some, Record.msgField]; omega
  have hrec := encodeRecord_some_length_le s
  unfold Record.encSession at hrec; simp only [List.length_append] at hrec
  have := uint32Field_length_le 1 s.state.sessionVersion
  have h2 := bytesField_length_le 2 s.state.localIdentity.serialize; rw [identityKey_serialize_length] at h2
  have h3 : (Record.bytesField 3 ((s.state.remoteIdentity.map IdentityKey.serialize).getD [])).length ≤ 53 := by
    rcases s.state.remoteIdentity with _ | ik
    · simp [Record.bytesField]
    · have h := bytesField_length_le 3 ik.serialize; rw [identityKey_serialize_length] at h; exact h
  have h4 := bytesField_length_le 4 (HMAC.keyToBytes32 s.state.rootKey); rw [keyToBytes32_length] at h4
  have := uint32Field_length_le 5 s.state.previousCounter
  have h6 := hmsg 6 Record.encSenderChain s.state.senderChain 197 fun sc _ => by
    have ha := bytesField_length_le 1 sc.ratchetKey.publicKey.serialize; rw [publicKey_serialize_length] at ha
    have hb := bytesField_length_le 2 sc.ratchetKey.privateKey.bytes.toList; rw [List.Vector.toList_length] at hb
    have := lenField_length_le 3 (Record.encChainKey sc.chainKey); have := encChainKey_length_le sc.chainKey
    simp only [Record.encSenderChain, Record.msgField, List.length_append]; omega
  have := flatten_encReceiverChains_length_le s.state.receiverChains hrc_mk
  have h9 := hmsg 9 Record.encPendingPreKey s.pendingPreKey 113 fun p _ => by
    have := optUint32Field_length_le 1 p.preKeyId
    have hb := bytesField_length_le 2 p.baseKey.serialize; rw [publicKey_serialize_length] at hb
    have := int32Field_length_le 3 p.signedPreKeyId; have := uint64Field_length_le 4 p.timestamp
    simp only [Record.encPendingPreKey, List.length_append]; omega
  have := uint32Field_length_le 10 s.remoteRegistrationId; have := uint32Field_length_le 11 s.localRegistrationId
  have := bytesField_length_le 13 s.aliceBaseKey
  have h14 := hmsg 14 Record.encPendingKyber s.pendingKyberPreKey 20040 fun pkp hp => by
    rw [hp] at hkyber; have := uint32Field_length_le 1 pkp.preKeyId; have := bytesField_length_le 2 pkp.ciphertext
    simp only [Record.encPendingKyber, List.length_append]; omega
  have := bytesField_length_le 15 s.state.pqRatchetState
  unfold fileCapBytes; omega

private theorem nvXA_encodeRecordX_le_fileCap (s : SessionState HwBytes)
    (hrc : s.receiverChains = [⟨⟨nvSpkB.publicKey.bytes⟩, some ⟨nvKey0, 0#32⟩, []⟩])
    (hpq : s.pqRatchetState.length < 20000) :
    (encodeRecordUnderExtras (fun _ => nvXA) ⟨.A, s, 0, [0]⟩).length ≤ fileCapBytes := by
  rw [Symbolic.Swarm.CREF.Cli.encodeRecordX_eq_encodeRecord_pqSession]
  refine encodeRecord_some_length_le_fileCap _ (by simp [Symbolic.Swarm.CREF.Cli.pqSession_state, hrc])
    (fun rc hm => by
      simp only [Symbolic.Swarm.CREF.Cli.pqSession_state, hrc, List.mem_singleton] at hm
      subst hm; exact ⟨by simp, fun _ h => nomatch h⟩)
    (by rw [Symbolic.Swarm.CREF.Cli.pqSession_aliceBaseKey]
        simp [nvXA, initiatorRecordExtras, PublicKey.serialize, List.Vector.toList_length])
    (by rw [Symbolic.Swarm.CREF.Cli.pqSession_pendingKyberPreKey]
        cases s.pendingPreKey
        · trivial
        · simp [nvXA, initiatorRecordExtras, kyberKey, List.Vector.toList_length]) hpq

private theorem nvXA_encodeRecordX_lt_31 (s : SessionState HwBytes)
    (hrc : s.receiverChains = [⟨⟨nvSpkB.publicKey.bytes⟩, some ⟨nvKey0, 0#32⟩, []⟩])
    (hpq : s.pqRatchetState.length < 20000) :
    (encodeRecordUnderExtras (fun _ => nvXA) ⟨.A, s, 0, [0]⟩).length < 2 ^ 31 := by
  have h := nvXA_encodeRecordX_le_fileCap s hrc hpq; unfold fileCapBytes at h; omega

private theorem nv_wfPq_nvStA2 : PqxdhPartyInSpecDomain nvW nvStA2 := by
  have hInit : initiateState nvX nvW .A nvStA0.me nvBundleB nvTapeA = some (nvXA, ⟨.A, nvSA0, 0, [0]⟩) := by
    have h1 := nv_step1_init; unfold pqInitModel at h1
    rw [show nvStA0.trusts ⟨⟨nvBundleB.idPub⟩⟩ = true from rfl, show nvStA0.party = .A from rfl] at h1
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
    cases hi : initiateState nvX nvW .A nvStA0.me nvBundleB nvTapeA with
    | none => rw [hi] at h1; cases h1
    | some xg =>
      rcases xg with ⟨x0, g0⟩; rw [hi] at h1
      simpa [nvStA1] using congrArg PqParty.session (Prod.mk.inj (Option.some.inj (Option.some.inj h1))).1
  have hR1 : ReachablePqxdhSession nvW nvStA2.me nvXA
      (((pqxdhSessionParams nvW).send ⟨.A, nvSA0, 0, [0]⟩ nvPt1 nvCoins64A).1) :=
    ReachablePqxdhSession.send nvPt1 nvCoins64A
      (ReachablePqxdhSession.initiate nvX .A nvStA0.me nvBundleB nvTapeA nvXA ⟨.A, nvSA0, 0, [0]⟩ hInit)
      (nvXA_encodeRecordX_lt_31 nvSA0 rfl (by decide))
  have hSendEq : ((pqxdhSessionParams nvW).send ⟨.A, nvSA0, 0, [0]⟩ nvPt1 nvCoins64A).1.party = .A ∧
      ((pqxdhSessionParams nvW).send ⟨.A, nvSA0, 0, [0]⟩ nvPt1 nvCoins64A).1.session = nvSA1 := by
    have hm := nv_msgEncrypt1; unfold pqxdhSessionParams at hm; unfold pqxdhSessionParams Params.send
    dsimp only at hm ⊢; rw [hm]; exact ⟨rfl, rfl⟩
  have hleCap := nvXA_encodeRecordX_le_fileCap nvSA1 rfl nvPqA1_len_lt
  have hlt31 := nvXA_encodeRecordX_lt_31 nvSA1 rfl nvPqA1_len_lt
  refine ⟨fun x g hs => ?_, fun f hf => ?_, by decide, by decide, by decide, by decide⟩
  · cases Option.some.inj (hs : some (nvXA, (⟨.A, nvSA1, 0, [0]⟩ : GhostState HwBytes)) = some (x, g))
    exact ⟨⟨_, hR1, hSendEq.1, hSendEq.2⟩, rfl, hlt31⟩
  · unfold encodeDir at hf
    simp only [show nvStA2.party = .A from rfl, show nvStA2.signed = [] from rfl,
      show nvStA2.oneTime = [] from rfl, show nvStA2.kyberOneTime = [] from rfl,
      show nvStA2.kyberLastResort = [] from rfl, show nvStA2.peerId = some ⟨nvIdB.publicKey⟩ from rfl,
      show nvStA2.session = some (nvXA, ⟨.A, nvSA1, 0, [0]⟩) from rfl,
      Party.other, List.map_nil, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · have hta : (textBytes (partyAddress .A).text).length = 38 :=
        Symbolic.Proofs.Tests.Refinement.Cli.length_textBytes_alice
      exact ⟨by dsimp only; rw [hta]; decide, fun _ => by dsimp only [fileCapBytes]; rw [hta]; decide⟩
    · have hkp : (CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
          ⟨djbKey (keyPairOf nvW.C nvStA2.me.idPriv).publicKey.bytes, nvStA2.me.idPriv.toList⟩).length < fileCapBytes := by
        dsimp only [fileCapBytes]
        simp [CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode,
          CryptoVerification.RecordCodecs.encodeProto3BytesField,
          CryptoVerification.LibsignalProtoCodec.encodeBytesField,
          CryptoVerification.LibsignalProtoCodec.encodeKey,
          CryptoVerification.LibsignalProtoCodec.WireType.toNat,
          CryptoVerification.LibsignalProtoCodec.encodeVarint, djbKey]; decide
      exact ⟨by dsimp only; unfold fileCapBytes at hkp; omega, fun _ => Nat.le_of_lt hkp⟩
    · exact ⟨by dsimp only; decide, fun _ => by dsimp only [fileCapBytes]; decide⟩
    · exact ⟨by dsimp only; rw [Symbolic.Swarm.CREF.TR.Pure.identityKey_serialize_length]; decide,
        fun _ => by dsimp only [fileCapBytes]; rw [Symbolic.Swarm.CREF.TR.Pure.identityKey_serialize_length]; decide⟩
    · exact ⟨hlt31, fun _ => hleCap⟩

/-- Running the 5-step CLI model roundtrip from empty-session `PqParty` states with SPQR V1 active
succeeds and produces a non-empty V1 SPQR ratchet state. -/
theorem _root_.Symbolic.Tests.Refinement.Cli.pqRecvWhisper_nonvacuous_spqr_on :
    nvStA0.session = none ∧ nvStB0.session = none ∧
    ∃ (stA1 stA2 stB1 stB2 stA3 : PqParty) (m1 : PreKeyMessageFields) (wire1 wire2 body2 : HwBytes),
      pqInitModel nvX nvW nvStA0 nvBundleB nvTapeA = some (some (stA1, [])) ∧
      pqSendModel nvW stA1 nvPt1 nvCoins64A = some (some (stA2, wire1)) ∧
      wire1 = wirePrekey :: m1.bytes ∧
      pqRecvPrekeyModel nvX nvW nvStB0 m1 8#256 = some (some (stB1, nvPt1)) ∧
      pqSendModel nvW stB1 nvPt2 nvCoins64B = some (some (stB2, wire2)) ∧
      wire2 = wireWhisper :: body2 ∧
      pqRecvWhisperModel nvW stA2 body2 9#256 = some (some (stA3, nvPt2)) ∧
      ∃ x3 g3, stA3.session = some (x3, g3) ∧ g3.session.pqRatchetState ≠ [] := by
  obtain ⟨sA2, hstep5, hsA2pq⟩ := nv_step5_recvA
  exact ⟨rfl, rfl, nvStA1, nvStA2, nvStB1, nvStB2,
    { nvStA2 with peerId := some ⟨nvIdB.publicKey⟩, session := some (nvXA, ⟨.A, sA2, 0, [0]⟩) },
    nvM1, nvWire1, nvWire2, nvBody2, nv_step1_init, nv_step2_sendA, rfl, nv_step3_recvB,
    nv_step4_sendB, rfl, hstep5, nvXA, ⟨.A, sA2, 0, [0]⟩, rfl, hsA2pq ▸ nvPqA2_ne_nil⟩

/-- Satisfiability of `PqModelPost` on an accepted SPQR-ON whisper `recv` call inside
`PqxdhPartyInSpecDomain` with a non-empty post-state V1 SPQR ratchet state. -/
theorem _root_.Symbolic.Tests.Refinement.Cli.pqModelPost_recvWhisper_nonvacuous_spqr_on
    (interp : CryptoProofLib.Refinement.ExternInterpretation) :
    ∃ (P : PEParams) (st st' : PqParty) (body pt : HwBytes) (rc : BitVec 256) (i : Inputs) (o : Outcome),
      PqxdhPartyInSpecDomain P st ∧
      body.length < 2 ^ 32 ∧
      i = pqRecvInputs P st (wireWhisper :: body) rc ∧
      pqRecvWhisperModel P st body rc = some (some (st', pt)) ∧
      o = pqxdhExpectedOutcome P i (some (some (st', pt))) ∧
      (∃ out fs, o = .exited 0 out fs) ∧
      (∃ x' g', st'.session = some (x', g') ∧ g'.session.pqRatchetState ≠ []) ∧
      DY.Libsignal.Composed.Refinement.Cli.PqModelPost interp P i o := by
  obtain ⟨sA2, hstep5, hsA2pq⟩ := nv_step5_recvA
  let st' : PqParty := { nvStA2 with peerId := some ⟨nvIdB.publicKey⟩, session := some (nvXA, ⟨.A, sA2, 0, [0]⟩) }
  let i : Inputs := pqRecvInputs nvW nvStA2 (wireWhisper :: nvBody2) 9#256
  let o : Outcome := pqxdhExpectedOutcome nvW i (some (some (st', nvPt2)))
  refine ⟨nvW, nvStA2, st', nvBody2, nvPt2, 9#256, i, o, nv_wfPq_nvStA2, by decide, rfl, hstep5, rfl,
    ⟨nvPt2, _, rfl⟩, ⟨nvXA, ⟨.A, sA2, 0, [0]⟩, rfl, hsA2pq ▸ nvPqA2_ne_nil⟩, ?_⟩
  exact DY.Libsignal.Composed.Refinement.Cli.sdet (fun _ => nvX) (fun _ => nvW) interp i o
    ⟨nvStA2, i, nv_wfPq_nvStA2, DY.Libsignal.Composed.Refinement.Cli.InputsEquiv.refl i,
      .inr (.inr (.inl ⟨nvBody2, 9#256, by decide, rfl, by rw [hstep5]⟩))⟩

end Symbolic.Proofs.Tests.Refinement.Cli.NonVacuityHelpers

namespace Symbolic.Tests.Refinement.Cli

/--
info: 'Symbolic.Tests.Refinement.Cli.pqRecvWhisper_nonvacuous_spqr_on' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pqRecvWhisper_nonvacuous_spqr_on

/--
info: 'Symbolic.Tests.Refinement.Cli.pqModelPost_recvWhisper_nonvacuous_spqr_on' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pqModelPost_recvWhisper_nonvacuous_spqr_on

end Symbolic.Tests.Refinement.Cli
