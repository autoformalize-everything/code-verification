/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Computational.Tier1b.RoundtripRefute
public import BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps
public import BugInjection.Proofs.Computational.Tier1b.WitnessCommon
public import BugInjection.Proofs.Computational.Tier1b.RealCryptoCerts
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExec -- proof-setup: allow-public-import
import Computational.Specifications.LibsignalCli.RealUnreachedPrims
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.CBCDec
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.Pqxdh1a
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.PoolAlloc3
import LibsignalBinary.Proofs.ProtoCodecRoundTrip

/-!
# Image-Free Computational Witness for `Synthetic/Bug13` (`synthetic-signal-msg-canonical-mac`)

Constructs a concrete valid post-`init` initiator `PqParty` (`bug13StA1`) and a non-canonical
whisper `SignalMessage` (`bug13WireBody`, identical to a valid canonical message `bug13SmCanon`
except that the leading version byte `0x44` is changed to `0x4f` while keeping the original
8-byte MAC tag), proving:
1. `bug13_stA1_in_domain`: `PqxdhPartyInSpecDomain realPEParams bug13StA1`.
2. `bug13_spqr_recv_ok`: fresh `.a2b` `spqrV1Init` states accept `bug13PqMsg = [0x02, 0x01, 0x00]`
   without `SampleNttExcuseCtx`.
3. `bug13_tryFrom_clean` / `bug13_tryFrom_mutant`: clean `SignalMessage.tryFrom` retains the
   raw `0x4f` wire bytes whereas `bug13SignalMessageTryFrom` canonicalizes `0x4f` back to `0x44`.
4. `bug13_clean_model_none`: clean `pqRecvWhisperModel` rejects `bug13WireBody` (`some none`,
   `exit 1`) because the 8-byte truncated SHA-256 HMAC under `0x4f` differs from `0x44`.
5. `bug13_ratchetDecSignal_dom_and_eval`: mutant `ratchetDecSignalDom` holds and
   `ratchetDecSignalEval` accepts `bug13SmCanon`, returning plaintext `[0x42#8]` (`exit 0 ≠ exit 1`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.Tier1b.Bug13Witness

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (bytesOfString initFsState)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519PubFromSecretRef x25519Ref)
open CryptoGames.LibsignalSession (
  ChainKey Crypto GhostState IdentityKey KeyPair MessageType PrivateKey PublicKey
  RatchetState SessionState ShaCompress SignalMessage SignalProtocolError TripleRatchet
  aesCbcDecrypt aesCbcEncrypt computeMac currentVersion
  macLength preKyberVersion serializeContent versionByte
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  recv spqrDeps spqrHkdfWith
)
open CryptoVerification.E2E (
  Bytes LocalIdentity PEParams PreKeyBundleFields RecordExtras
  ResponderPreKeySecrets UnreachedPqxdhPrimitives addrsOk_refl aesCbcDecrypt_aesCbcEncrypt'
  djbKey honestBundle initiateInput initiateKemCoins initiateState initiateTapeLen
  keyPairOf kyberKey modelPrims ofU8 pqxdhSessionParams
  pqxdhSpqrSession realUnreachedPrims serializedPartyAddresses
  toU8 u8Vec vecU8 wireWhisper
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome PqParty PqxdhPartyInSpecDomain
  cliProcessInputs maxPlaintextBytes observe partyAddress pqRecvInputs pqRecvWhisperModel
  pqxdhExpectedOutcome realCrypto realPEParams realPqxdhPrims stdinCapBytes
)
open CryptoGames.LibsignalSM.Proofs.Correctness (
  computeMac_length verifyMacWithAddresses_new
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (aes256Dec_aes256Enc)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTight topStateTight_length_le
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (PoolSerializeBounded)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (sessDec)
open BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps (spqrStateNoEkSentCt1)
open BugInjection.Proofs.Computational.Tier1b.WitnessCommon (
  decodeIdentityKey_ofSession_remote encodeBytesField_length_le encodeUint32Field_length_le
  honestBundle_signaturesVerify_real initiateKeys_some_abstract initiateState_of_initiateKeys_eq
  mut_exec_bind mut_exec_consume0 mut_exec_ensure0 mut_exec_fromSessionState mut_exec_get
  mut_exec_liftE mut_exec_modify mut_exec_onRatchet mut_exec_pure mut_exec_throw
  pqParty_in_domain_of_reachable realCrypto_x25519_ne_zero
  spqrStateNoEkSentCt1_initA spqr_recv_v2_preamble_ok
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDomWith cliRunEvalWith)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  evalTryDecryptWithState ratchetDecSignalDom ratchetDecSignalEval ratchetIsSelfSend
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  reachPqFor_topStateTight serviceIdParse_validCliName validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  chainsOk_of_ratEvalDhRatchetStep dirValidRead_pqInputsFor
  reachPqFor_encodeRecord_le_1209331_of_eq reachPqFor_session_clone_bounds
  sessionDataBounded_of_parts sessionDataParts_ratTryDecrypt sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_peer_session_fsView_for evalLoadSession_pqInputsFor ext_dirValidRead_nil
  storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre defaultHrmModelOps reachPqFor_senderChainClamped
  sessDeserBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor addrOfParty pqRecvInputsFor
  pqRecvInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  reachablePqxdhSessionFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open BugInjection.Proofs.Computational.Tier1b.RealCryptoCerts (
  certSk1 certSk3 certSk4 certSk6 certSk6Bytes certPk1 certPk3 certPk4
  certDh14 certDh36 certDh46
  certSk1_clamped certSk3_clamped certSk4_clamped certSk6_clamped
  certPk1_eq_ref certPk3_eq_ref certPk4_eq_ref
  certDh14_eq_ref certDh63_eq_ref certDh64_eq_ref
  certKyberEncaps_e0
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (
  compKyberCt0 compKyberCt0_length compKyberE0 compKyberPk compKyberPk_length
  compKyberSs0 compKyberSs0_length
)

/-! ## 1. Mutated `SignalMessage::try_from` Model & SPQR V2 Preamble -/

/-- Exact pure model of `Bug13`'s patched `SignalMessage::try_from`: after protobuf decoding,
re-encodes `(((v & 0xF) << 4) | 4) :: encode(proto) ++ mac` into `serialized`. -/
@[expose] def bug13SignalMessageTryFrom (value : List (BitVec 8)) :
    Except SignalProtocolError SignalMessage := do
  if value.length < macLength + 1 then throw (.ciphertextMessageTooShort value.length)
  let v := (value.headD 0) >>> 4
  if v < preKyberVersion then throw (.legacyCiphertextVersion v)
  if currentVersion < v then throw (.unrecognizedCiphertextVersion v)
  let some p := protoSignalCodec.decode ((value.take (value.length - macLength)).drop 1)
    | throw .invalidProtobufEncoding
  let canonical : List (BitVec 8) :=
    (((v &&& 0x0f#8) <<< 4) ||| currentVersion) ::
      protoSignalCodec.encode p ++ value.drop (value.length - macLength)
  let some rk := p.ratchetKey | throw .invalidProtobufEncoding
  let senderRatchetKey ← PublicKey.deserialize rk
  let some counter := p.counter | throw .invalidProtobufEncoding
  let some ciphertext := p.ciphertext | throw .invalidProtobufEncoding
  return { messageVersion := v, senderRatchetKey, counter,
           previousCounter := p.previousCounter.getD 0, ciphertext,
           pqRatchet := p.pqRatchet.getD [], addresses := p.addresses,
           serialized := canonical }

/-- Mutated `CliProtocolModelOps` SPQR recv termination predicate for `Bug13`
(no `SampleNTT` excuse, `spqrStateNoEkSentCt1` SPQR recv termination, non-panicking `spqr::recv`). -/
@[expose] def bug13SpqrRecvTerminates (stBs msgBs : List (BitVec 8)) : Prop :=
  spqrStateNoEkSentCt1 realCrypto.F realPqxdhPrims.K stBs ∧
  (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic =
    false

/-- 3-byte SPQR v2 preamble (`version = 2 > 1, epoch = 1, index = 0`): triggers the
`msg.version > currentVersion` branch of `spqr::recv`, returning `key = some []` (`salt = none`)
with zero ML-KEM calls. -/
@[expose] def bug13PqMsg : List (BitVec 8) := [0x02#8, 0x01#8, 0x00#8]

theorem bug13_spqr_recv_ok (pqr0 : BitVec 256) :
    ∃ st1 : List (BitVec 8),
      recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug13PqMsg =
      .ok { state := st1, key := some [] } :=
  spqr_recv_v2_preamble_ok pqr0

private theorem bug13_spqr_model_ok (pqr0 : BitVec 256) :
    ∃ st1 : List (BitVec 8),
      recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug13PqMsg =
        .ok { state := st1, key := some [] } ∧
      (pqxdhSpqrSession realPEParams).recv
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug13PqMsg = .ok (st1, none) ∧
      (pqxdhSpqrSession realPEParams).recvPanics
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug13PqMsg = false := by
  obtain ⟨st1, hspqr⟩ := bug13_spqr_recv_ok pqr0
  have hinit_eq : (pqxdhSpqrSession realPEParams).init .a2b pqr0 =
      CryptoVerification.LibsignalSpqrV1.spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqr0 := rfl
  refine ⟨st1, hspqr, ?_, ?_⟩ <;> (
    rw [hinit_eq] at hspqr
    unfold pqxdhSpqrSession CryptoVerification.LibsignalSpqrV1.spqrV1Session
    rw [CryptoVerification.LibsignalSpqrV1.spqrV1_eq]
    dsimp only [CryptoVerification.LibsignalSpqrV1.spqrV1Assembled,
      CryptoVerification.LibsignalSpqrV1.toSpqrModel,
      CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith,
      CryptoVerification.LibsignalSpqrV1.recvPanicsB]
    rw [show realPEParams.C.F = realCrypto.F from rfl,
      show realPEParams.Q.K = realPqxdhPrims.K from rfl, hspqr]; try rfl)

/-! ## 2. Concrete Post-`init` Alice `bug13StA1` & Non-Canonical Whisper Witness -/

@[expose] def bug13MeA : LocalIdentity := { idPriv := certSk1, regId := 1#32 }
@[expose] def bug13MeB : LocalIdentity := { idPriv := certSk3, regId := 2#32 }
@[expose] def bug13SpkPriv : List.Vector (BitVec 8) 32 := certSk4

private def bug13KlrPub : List.Vector (BitVec 8) 1568 := ⟨compKyberPk, compKyberPk_length⟩
private def bug13KlrSec : List.Vector (BitVec 8) 3168 := List.Vector.replicate 3168 0#8

private def bug13KB : ResponderPreKeySecrets :=
  { spkId := 1#32, spkPriv := bug13SpkPriv, kpkId := 1#32,
    kpkPub := bug13KlrPub, kpkSec := bug13KlrSec, opk := none }

private def bug13TInit : List.Vector (BitVec 8) initiateTapeLen :=
  List.Vector.ofFn fun j : Fin initiateTapeLen =>
    if j.val < 32 then certSk6Bytes.getD j.val 0#8
    else if 32 ≤ j.val ∧ j.val < 160 ∧ (j.val - 32) % 4 = 0 then
      compKyberE0.getD ((j.val - 32) / 4) 0#8
    else 0#8

private theorem bug13TInit_kemCoins : (initiateKemCoins bug13TInit).toList = compKyberE0 := by
  rfl_kernel

private theorem bug13TInit_ekASk : bug13TInit.toList.take 32 = certSk6Bytes := by
  rfl_kernel

private noncomputable def bug13X : UnreachedPqxdhPrimitives :=
  realUnreachedPrims (fun _ => (List.replicate 1568 0, List.replicate 3168 0))

private noncomputable def bug13SpkSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec bug13MeB.idPriv
    (djbKey (keyPairOf realPEParams.C bug13SpkPriv).publicKey.bytes)
    (List.Vector.replicate 64 0#8)

private noncomputable def bug13KlrSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec bug13MeB.idPriv
    (kyberKey bug13KlrPub) (List.Vector.replicate 64 0#8)

private noncomputable def bug13BundleB : PreKeyBundleFields :=
  honestBundle realPEParams.C bug13MeB bug13KB bug13SpkSig bug13KlrSig

/-- Fast computable counterpart of Alice's `idA`, `idB`, `spkB`, and `ck0` using certified
`RealCryptoCerts` literals (`certPk1/3/4`, `certDh14/36/46`, `compKyberSs0`). -/
@[expose] def bug13IdAPubFast : List.Vector (BitVec 8) 32 := certPk1
@[expose] def bug13IdBPubFast : List.Vector (BitVec 8) 32 := certPk3
@[expose] def bug13SpkPubFast : List.Vector (BitVec 8) 32 := certPk4
@[expose] def bug13EkASk : List.Vector (BitVec 8) 32 := certSk6

@[expose] def bug13ShaPrims : SignalPqxdh.Primitives :=
  { x25519 := fun _ _ => []
    x25519Base := fun _ => []
    isCanonical := fun _ => false
    sigPkGen := fun _ => []
    sigSign := fun _ _ _ => []
    sigVerify := fun _ _ _ => false
    sha512 := fun _ => []
    scalarMul := fun _ _ => []
    scalarAdd := fun _ _ => []
    scalarFromBytesModOrder := fun _ => []
    scalarFromWide := fun _ => []
    montToEd := fun _ _ => none
    isTorsionFree := fun _ => false
    edNeg := fun p => p
    doubleScalarMulBasepoint := fun _ p _ => p
    compress := fun _ => []
    kemKeyGen := fun _ => ([], [])
    kemEncaps := fun _ _ => none
    kemDecaps := fun _ _ => none
    hkdfDerive96 := fun _ => ⟨[], [], []⟩
    rootCreateChain := fun _ _ => ([], [])
    chainKdfSeed := fun _ => []
    chainKdfNext := fun _ => []
    spqrInitSend := fun _ _ => none
    spqrInitRecv := fun _ _ => none
    deriveMsgKeys := fun _ _ => ⟨[], [], []⟩
    aeadEnc := fun _ _ _ => []
    aeadDec := fun _ _ _ => none
    pow8 := fun _ => []
    isValidDhTriple := fun _ _ _ => false
    sha256Compress := fun st blk =>
      CryptoVerification.E2E.sha256StateBytes
        (realCrypto.F (CryptoVerification.E2E.sha256StateOf st) (ofU8 blk))
    sha512Compress := fun _ _ => []
    aesEncBlock := fun _ _ => []
    aesDecBlock := fun _ _ => [] }

@[expose] def bug13DrKeyFast : SignalPqxdh.DRKey :=
  SignalPqxdh.hkdfDerive96Ref bug13ShaPrims
    (SignalPqxdh.buildSecrets (vecU8 certDh14) (vecU8 certDh36) (vecU8 certDh46)
      none (toU8 compKyberSs0))

@[expose] def bug13Ck0Fast : BitVec 256 := bytesToKey32 (ofU8 bug13DrKeyFast.chainKey)

private theorem bug13_idA_eq_fast :
    (keyPairOf realPEParams.C bug13MeA.idPriv).publicKey.bytes = bug13IdAPubFast := by
  change x25519PubFromSecretRef (clampScalar certSk1) = certPk1
  rw [certSk1_clamped, certPk1_eq_ref]

private theorem bug13_idA_pk_eq_fast :
    (keyPairOf realPEParams.C bug13MeA.idPriv).publicKey = ⟨bug13IdAPubFast⟩ :=
  congrArg PublicKey.mk bug13_idA_eq_fast

private theorem bug13_idB_eq_fast : bug13BundleB.idPub = bug13IdBPubFast := by
  change x25519PubFromSecretRef (clampScalar certSk3) = certPk3
  rw [certSk3_clamped, certPk3_eq_ref]

private theorem bug13_spk_eq_fast : bug13BundleB.spkPub = bug13SpkPubFast := by
  change x25519PubFromSecretRef (clampScalar certSk4) = certPk4
  rw [certSk4_clamped, certPk4_eq_ref]

private theorem bug13_kemEncaps_fast :
    realPEParams.Q.encaps bug13KlrPub (initiateKemCoins bug13TInit) =
      (⟨compKyberCt0, compKyberCt0_length⟩, ⟨compKyberSs0, compKyberSs0_length⟩) :=
  certKyberEncaps_e0 (initiateKemCoins bug13TInit) bug13TInit_kemCoins

private theorem bug13_initiateKeys_eq :
    ∃ hdr, SignalPqxdh.Model.initiateKeys (modelPrims bug13X realPEParams)
      (initiateInput realPEParams bug13MeA bug13BundleB bug13TInit) = some (bug13DrKeyFast, hdr) := by
  obtain ⟨hdr, hIK⟩ := initiateKeys_some_abstract bug13X realPEParams bug13MeA bug13MeB bug13KB
    bug13SpkSig bug13KlrSig bug13TInit rfl (honestBundle_signaturesVerify_real bug13MeB bug13KB)
    realCrypto_x25519_ne_zero
  set P := modelPrims bug13X realPEParams
  set inp := initiateInput realPEParams bug13MeA bug13BundleB bug13TInit
  have hek_vec : u8Vec 32 inp.ekASk = bug13EkASk := by
    apply List.Vector.eq
    change List.take 32 (ofU8 (toU8 (bug13TInit.toList.take 32)) ++ List.replicate 32 0#8) =
      bug13EkASk.toList
    have hof : ofU8 (toU8 (bug13TInit.toList.take 32)) = bug13TInit.toList.take 32 := by
      simp [ofU8, toU8, Function.comp_def]
    rw [hof, bug13TInit_ekASk]
    have hlen6 : certSk6Bytes.length = 32 := certSk6.2
    rw [List.take_append_of_le_length (by rw [hlen6]), List.take_of_length_le (by rw [hlen6])]; rfl
  have hdh1_eq : P.x25519 inp.ikASk inp.bundle.spkB = vecU8 certDh14 := by
    dsimp only [P, inp, initiateInput, modelPrims, CryptoVerification.E2E.blockLevelPrims]
    rw [CryptoVerification.E2E.u8Vec_vecU8, CryptoVerification.E2E.u8Vec_vecU8]
    change vecU8 (x25519Ref (clampScalar (clampScalar certSk1)) bug13BundleB.spkPub) = _
    rw [certSk1_clamped, certSk1_clamped, bug13_spk_eq_fast]
    exact congrArg vecU8 certDh14_eq_ref
  have hdh2_eq : P.x25519 inp.ekASk inp.bundle.ikB = vecU8 certDh36 := by
    dsimp only [P, modelPrims, CryptoVerification.E2E.blockLevelPrims]
    rw [hek_vec]; dsimp only [inp, initiateInput]; rw [CryptoVerification.E2E.u8Vec_vecU8]
    change vecU8 (x25519Ref (clampScalar certSk6) bug13BundleB.idPub) = _
    rw [certSk6_clamped, bug13_idB_eq_fast]
    exact congrArg vecU8 certDh63_eq_ref
  have hdh3_eq : P.x25519 inp.ekASk inp.bundle.spkB = vecU8 certDh46 := by
    dsimp only [P, modelPrims, CryptoVerification.E2E.blockLevelPrims]
    rw [hek_vec]; dsimp only [inp, initiateInput]; rw [CryptoVerification.E2E.u8Vec_vecU8]
    change vecU8 (x25519Ref (clampScalar certSk6) bug13BundleB.spkPub) = _
    rw [certSk6_clamped, bug13_spk_eq_fast]
    exact congrArg vecU8 certDh64_eq_ref
  have hhkdf_eq : ∀ secrets, P.hkdfDerive96 secrets =
      SignalPqxdh.hkdfDerive96Ref bug13ShaPrims secrets := fun _ => rfl
  refine ⟨hdr, ?_⟩
  dsimp only [inp, bug13BundleB] at hdh1_eq hdh2_eq hdh3_eq ⊢
  rw [hIK, hhkdf_eq, hdh1_eq, hdh2_eq, hdh3_eq,
    show realPEParams.Q.encaps bug13KB.kpkPub (initiateKemCoins bug13TInit) =
      (⟨compKyberCt0, compKyberCt0_length⟩, ⟨compKyberSs0, compKyberSs0_length⟩) from
      bug13_kemEncaps_fast]
  rfl

private theorem bug13_initiateState_some :
    ∃ (xA : RecordExtras) (gA : GhostState Bytes)
      (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState bug13X realPEParams .A bug13MeA bug13BundleB bug13TInit = some (xA, gA) ∧
      gA.party = .A ∧ gA.epoch = 0 ∧ gA.chainEpochs = [0] ∧
      gA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf realPEParams.C bug13MeA.idPriv).publicKey⟩
            ⟨⟨bug13BundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨bug13BundleB.spkPub⟩ ⟨bug13Ck0Fast, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage := by
  obtain ⟨hdr, hIK⟩ := bug13_initiateKeys_eq
  exact initiateState_of_initiateKeys_eq bug13X realPEParams bug13MeA bug13MeB bug13KB
    bug13SpkSig bug13KlrSig bug13TInit bug13DrKeyFast hdr hIK realCrypto_x25519_ne_zero

private noncomputable def bug13XA : RecordExtras := Classical.choose bug13_initiateState_some
private noncomputable def bug13GA : GhostState Bytes :=
  Classical.choose (Classical.choose_spec bug13_initiateState_some)

private theorem bug13_init_spec :
    ∃ (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState bug13X realPEParams .A bug13MeA bug13BundleB bug13TInit =
        some (bug13XA, bug13GA) ∧
      bug13GA.party = .A ∧ bug13GA.epoch = 0 ∧ bug13GA.chainEpochs = [0] ∧
      bug13GA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf realPEParams.C bug13MeA.idPriv).publicKey⟩
            ⟨⟨bug13BundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨bug13BundleB.spkPub⟩ ⟨bug13Ck0Fast, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage :=
  Classical.choose_spec (Classical.choose_spec bug13_initiateState_some)

/-- Concrete post-`init` initiator `PqParty` for `Synthetic/Bug13`. -/
noncomputable def bug13StA1 : PqParty :=
  { party := .A, me := bug13MeA, peerId := some ⟨⟨bug13BundleB.idPub⟩⟩,
    session := some (bug13XA, bug13GA),
    signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] }

/-- `bug13StA1` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem bug13_stA1_in_domain : PqxdhPartyInSpecDomain realPEParams bug13StA1 := by
  obtain ⟨_, _, _, hinit, hparty, _, _, _⟩ := bug13_init_spec
  exact pqParty_in_domain_of_reachable .A bug13MeA ⟨⟨bug13BundleB.idPub⟩⟩ bug13XA bug13GA
    (.initiate bug13X .A bug13MeA bug13BundleB bug13TInit bug13XA bug13GA hinit) hparty

/-- Concrete 1-byte plaintext (`"B"`). -/
@[expose] def bug13Plaintext : List (BitVec 8) := [0x42#8]

/-- Concrete message keys derived from Alice's initial receiver chain key `bug13Ck0Fast`
with empty SPQR salt (`none`). -/
@[expose] def bug13Mk : CryptoGames.LibsignalSession.MessageKeys :=
  ((⟨bug13Ck0Fast, 0#32⟩ : ChainKey).messageKeys realCrypto.F).generateKeys realCrypto.F none

/-- Concrete AES-256-CBC ciphertext encrypting `bug13Plaintext`. -/
@[expose] def bug13Ctext : List (BitVec 8) :=
  aesCbcEncrypt realCrypto.E bug13Mk.cipherKey bug13Mk.iv bug13Plaintext

/-- Concrete serialized party addresses `(Bob, Alice)` expected by Alice on receive. -/
@[expose] def bug13Addrs : Option (List (BitVec 8)) :=
  serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .B .A

/-- Concrete 36-byte serialized party addresses `(Bob, Alice)` (no `String` ops, kernel-reducible). -/
@[expose] def bug13AddrsLit : List (BitVec 8) :=
  [0x00#8, 0x5d#8, 0x3e#8, 0x2f#8, 0x10#8, 0x7a#8, 0x8b#8, 0x4c#8, 0x9d#8,
   0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8, 0xd4#8, 0xe5#8, 0xf6#8, 0x01#8,
   0x00#8, 0x8a#8, 0x6f#8, 0x1c#8, 0x2e#8, 0x3b#8, 0x4d#8, 0x4e#8, 0x5f#8,
   0x9a#8, 0x0b#8, 0x1c#8, 0x2d#8, 0x3e#8, 0x4f#8, 0x5a#8, 0x6b#8, 0x01#8]

private theorem bug13Addrs_eq_lit : bug13Addrs = some bug13AddrsLit := by
  unfold bug13Addrs serializedPartyAddresses
  have hA : CryptoVerification.LibsignalTripleRatchetRepr.utf8
      (CryptoVerification.E2E.partyAddressName .A) = bytesOfString (partyAddress .A).name :=
    LibsignalBinary.Proofs.Cli.AddressParamDefs.utf8_validCliName
      (validCliAddress_of_pair validAddressPair_partyAddress .A)
  have hB : CryptoVerification.LibsignalTripleRatchetRepr.utf8
      (CryptoVerification.E2E.partyAddressName .B) = bytesOfString (partyAddress .B).name :=
    LibsignalBinary.Proofs.Cli.AddressParamDefs.utf8_validCliName
      (validCliAddress_of_pair validAddressPair_partyAddress .B)
  rw [hA, hB]
  unfold CryptoVerification.LibsignalTripleRatchetRepr.serviceIdParse
  rw [CryptoVerification.LibsignalTripleRatchetRepr.pniPrefix_word]
  decide

private def bug13ProtoMsg : CryptoGames.LibsignalSession.ProtoSignalMessage :=
  { ratchetKey := some (⟨bug13SpkPubFast⟩ : PublicKey).serialize
    counter := some 0#32, previousCounter := some 0#32
    ciphertext := some bug13Ctext, pqRatchet := some bug13PqMsg, addresses := bug13Addrs }

/-- Concrete canonical whisper `SignalMessage` (version byte `0x44`, valid 8-byte MAC). -/
@[expose] def bug13SmCanon : SignalMessage :=
  SignalMessage.new realCrypto.F protoSignalCodec currentVersion bug13Mk.macKey bug13Addrs
    ⟨bug13SpkPubFast⟩ 0#32 0#32 bug13Ctext
    ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13PqMsg

/-- Non-canonical whisper wire body: identical to `bug13SmCanon.serialized` except that byte `0`
is changed from `0x44` to `0x4f` while keeping the original MAC tag unchanged. -/
@[expose] def bug13WireBody : List (BitVec 8) := 0x4f#8 :: bug13SmCanon.serialized.tail

/-- Concrete `recv` CLI input for `Synthetic/Bug13` (`2 ‖ bug13WireBody`, coins `0^32`). -/
@[expose] noncomputable def bug13RecvInp : Inputs :=
  pqRecvInputs realPEParams bug13StA1 (wireWhisper :: bug13WireBody) 0#256

/-- `bug13RecvInp.argv` matches `Cmd.recv (partyAddress .B)`. -/
theorem bug13RecvInp_argv : bug13RecvInp.argv = (Cmd.recv (partyAddress .B)).argv := by
  simp [bug13RecvInp, pqRecvInputs, CryptoVerification.SignalSession.pqInputs, bug13StA1]

private theorem bug13Ctext_length : bug13Ctext.length = 16 := by
  dsimp only [bug13Ctext, bug13Plaintext]
  rw [CryptoVerification.E2E.aesCbcEncrypt_length]; rfl

private theorem bug13_proto_roundtrip :
    protoSignalCodec.decode (protoSignalCodec.encode bug13ProtoMsg) = some bug13ProtoMsg := by
  apply CryptoVerification.LibsignalProtoCodec.protoSignalCodec_roundTrip
  intro v hv
  dsimp only [bug13ProtoMsg] at hv
  rcases hv with hv | hv | hv | hv
  · simp only [Option.some.injEq] at hv; subst hv
    rw [CryptoVerification.LibsignalSession.publicKey_serialize_length]; norm_num
  · simp only [Option.some.injEq] at hv; subst hv; rw [bug13Ctext_length]; omega
  · simp only [Option.some.injEq] at hv; subst hv; decide
  · rw [bug13Addrs_eq_lit] at hv; simp only [Option.some.injEq] at hv; subst hv; decide

private theorem bug13_proto_len_le : (protoSignalCodec.encode bug13ProtoMsg).length ≤ 1000 := by
  dsimp only [bug13ProtoMsg]; rw [bug13Addrs_eq_lit]
  unfold protoSignalCodec CryptoVerification.LibsignalProtoCodec.encode
  simp only [List.length_append]
  have := encodeBytesField_length_le 1 (⟨bug13SpkPubFast⟩ : PublicKey).serialize
  have := CryptoVerification.LibsignalSession.publicKey_serialize_length ⟨bug13SpkPubFast⟩
  have := encodeUint32Field_length_le 2 0#32
  have := encodeUint32Field_length_le 3 0#32
  have := encodeBytesField_length_le 4 bug13Ctext
  have := bug13Ctext_length
  have := encodeBytesField_length_le 5 bug13PqMsg
  have : bug13PqMsg.length = 3 := rfl
  have := encodeBytesField_length_le 6 bug13AddrsLit
  have : bug13AddrsLit.length = 36 := rfl
  omega

private theorem bug13_wire_parse (b : BitVec 8) :
    let body := b :: bug13SmCanon.serialized.tail
    let macBs := computeMac realCrypto.F ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
      (serializeContent protoSignalCodec currentVersion ⟨bug13SpkPubFast⟩ 0#32 0#32
        bug13Ctext bug13PqMsg bug13Addrs)
    ¬ (body.length < macLength + 1) ∧
    protoSignalCodec.decode ((body.take (body.length - macLength)).drop 1) = some bug13ProtoMsg ∧
    body.drop (body.length - macLength) = macBs := by
  intro body macBs
  set protoBs := protoSignalCodec.encode bug13ProtoMsg
  have hml : macBs.length = macLength := computeMac_length _ _ _ _ _
  have hwb : body = b :: (protoBs ++ macBs) := rfl
  have hlen : body.length - macLength = protoBs.length + 1 := by
    rw [hwb, List.length_cons, List.length_append, hml]; omega
  refine ⟨by rw [hwb, List.length_cons, List.length_append, hml]; omega, ?_, ?_⟩
  · rw [hlen, hwb, List.take_succ_cons, List.drop_succ_cons, List.drop_zero, List.take_left]
    exact bug13_proto_roundtrip
  · rw [hlen, hwb, List.drop_succ_cons, List.drop_left]

private theorem bug13_tryFrom_of_ver (b : BitVec 8) (hb : b >>> 4 = currentVersion) :
    let body := b :: bug13SmCanon.serialized.tail
    SignalMessage.tryFrom protoSignalCodec body = .ok { bug13SmCanon with serialized := body } := by
  obtain ⟨hLenGe, hDec, _⟩ := bug13_wire_parse b
  unfold SignalMessage.tryFrom
  simp only [hLenGe, ↓reduceIte, show ((b :: bug13SmCanon.serialized.tail).headD 0 >>> 4 : BitVec 8) =
      currentVersion from hb,
    show ¬ (currentVersion < preKyberVersion) from by decide,
    show ¬ (currentVersion < currentVersion) from by decide, hDec]
  dsimp only [bug13ProtoMsg]
  rw [CryptoVerification.LibsignalSession.publicKey_deserialize_serialize ⟨bug13SpkPubFast⟩]; rfl

/-- Clean `SignalMessage.tryFrom` parses `bug13WireBody` while preserving the raw `0x4f` wire bytes
in `.serialized`. -/
theorem bug13_tryFrom_clean :
    SignalMessage.tryFrom protoSignalCodec bug13WireBody =
      .ok { bug13SmCanon with serialized := bug13WireBody } :=
  bug13_tryFrom_of_ver 0x4f#8 rfl

/-- Mutated `bug13SignalMessageTryFrom` canonicalizes `0x4f` back to `0x44` and returns the
exact canonical message `bug13SmCanon`. -/
theorem bug13_tryFrom_mutant :
    bug13SignalMessageTryFrom bug13WireBody = .ok bug13SmCanon := by
  obtain ⟨hLenGe, hDec, hMacEq⟩ := bug13_wire_parse 0x4f#8
  unfold bug13SignalMessageTryFrom bug13WireBody
  simp only [hLenGe, ↓reduceIte,
    show ((0x4f#8 :: bug13SmCanon.serialized.tail).headD 0 >>> 4 : BitVec 8) = currentVersion from rfl,
    show ¬ (currentVersion < preKyberVersion) from by decide,
    show ¬ (currentVersion < currentVersion) from by decide, hDec, hMacEq]
  dsimp only [bug13ProtoMsg]
  rw [CryptoVerification.LibsignalSession.publicKey_deserialize_serialize ⟨bug13SpkPubFast⟩]; rfl

@[expose] noncomputable def bug13ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    spqrRecvTerminates := bug13SpqrRecvTerminates
    allowSampleNttExcuse := False
    signalMsgTryFromDom := fun bs => bs = bug13WireBody
    signalMsgTryFromEval := bug13SignalMessageTryFrom
    signalMsgTryFrom_ser_len := by
      intro bs sm hdom hok; subst hdom; rw [bug13_tryFrom_mutant] at hok
      injection hok with hsm; subst hsm; rfl
    allowPksmTryFrom := False }

@[expose] noncomputable def bug13StoresSpqrOps : CliStoresSpqrOps :=
  { cliStoresSpqrOps with otrSendPre := fun _ _ _ _ => False }

@[expose] noncomputable def bug13HrmStack : Nat :=
  hrmStackMax bug13ProtocolOps bug13StoresSpqrOps

@[expose] noncomputable def bug13Hops : CliHrmModelOps :=
  { defaultHrmModelOps bug13ProtocolOps bug13StoresSpqrOps bug13HrmStack with
    initDom := fun _ _ _ _ _ _ _ _ _ _ => False
    decPrekeyDom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
    encDom := fun _ _ _ _ _ _ _ _ _ _ => False }

/-! ## 3. Fast SHA-256 Kernel Evaluation & MAC Verification Separation -/

private def withForcedBV32 {α : Type} (x : BitVec 32) (k : BitVec 32 → α) : α :=
  match x.toNat with | 0 => k 0#32 | n + 1 => k (BitVec.ofNat 32 (n + 1))

private theorem withForcedBV32_eq {α : Type} (x : BitVec 32) (k : BitVec 32 → α) :
    withForcedBV32 x k = k x := by
  unfold withForcedBV32
  cases hx : x.toNat with
  | zero => exact congrArg k (BitVec.eq_of_toNat_eq (by simp [hx]))
  | succ n =>
    exact congrArg k (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, ← hx, Nat.mod_eq_of_lt x.isLt]))

private def sha256ScheduleFast (w16 : List (BitVec 32)) : List (BitVec 32) :=
  (List.range 48).foldl (fun ws i =>
    withForcedBV32
      (ws.getD i 0#32 +
        LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256SmallSigma0 (ws.getD (i + 1) 0#32) +
        ws.getD (i + 9) 0#32 +
        LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256SmallSigma1 (ws.getD (i + 14) 0#32))
      fun next => ws ++ [next]) (w16.take 16)

private theorem sha256ScheduleFast_eq (w16 : List (BitVec 32)) :
    sha256ScheduleFast w16 =
      LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256Schedule w16 := by
  unfold sha256ScheduleFast LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256Schedule
  simp only [withForcedBV32_eq]

private def sha256RoundFast (st : List (BitVec 32)) (k w : BitVec 32) : List (BitVec 32) :=
  let a := st.getD 0 0#32; let b := st.getD 1 0#32; let c := st.getD 2 0#32
  let d := st.getD 3 0#32; let e := st.getD 4 0#32; let f := st.getD 5 0#32
  let g := st.getD 6 0#32; let h := st.getD 7 0#32
  withForcedBV32
    (h + LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256BigSigma1 e +
      LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256Ch e f g + k + w) fun t1 =>
  withForcedBV32
    (LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256BigSigma0 a +
      LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256Maj a b c) fun t2 =>
  withForcedBV32 (t1 + t2) fun a' =>
  withForcedBV32 (d + t1) fun e' => [a', a, b, c, e', e, f, g]

private theorem sha256RoundFast_eq (st : List (BitVec 32)) (k w : BitVec 32) :
    sha256RoundFast st k w =
      LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256Round st k w := by
  unfold sha256RoundFast LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256Round
  simp only [withForcedBV32_eq]

private def sha256CompressBlockFast (st : List (BitVec 32)) (block : List (BitVec 8)) :
    List (BitVec 32) :=
  let w16 := (List.range 16).map fun i =>
    LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.beU32OfBytes
      ((block.drop (4 * i)).take 4)
  let ws := sha256ScheduleFast w16
  let st' := (List.range 64).foldl (fun cur i =>
    sha256RoundFast cur
      (LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256K.getD i 0#32)
      (ws.getD i 0#32)) st
  (List.range 8).map fun i => withForcedBV32 (st.getD i 0#32 + st'.getD i 0#32) id

private theorem sha256CompressBlockFast_eq (st : List (BitVec 32)) (block : List (BitVec 8)) :
    sha256CompressBlockFast st block =
      LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256CompressBlock st block := by
  unfold sha256CompressBlockFast
    LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref.sha256CompressBlock
  simp only [sha256ScheduleFast_eq, sha256RoundFast_eq, withForcedBV32_eq, id]

private def sha256CompressFast (st : CryptoGames.HMAC.ShaState) (block : List (BitVec 8)) :
    CryptoGames.HMAC.ShaState :=
  ⟨sha256CompressBlockFast st.toList block, by simp [sha256CompressBlockFast]⟩

private theorem realCrypto_F_eq_fast : realCrypto.F = sha256CompressFast := by
  funext st blk
  change CryptoVerification.LibsignalSpqrV1.sha256Compress st blk = sha256CompressFast st blk
  rw [← LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge.sha256CompressState_eq_spqrSha256Compress]
  exact List.Vector.eq _ _ (sha256CompressBlockFast_eq st.toList blk).symm

private def bug13Ck0Lit : BitVec 256 :=
  0x581d20107aae6767563bbd6c30ffcb2308ac037dd0a787dfe01266f23b56aac3#256

private def bug13MkLit : CryptoGames.LibsignalSession.MessageKeys :=
  ⟨0x84697d74eb51b10b47454e6847f0d63f26d3a0b712ee7f50edfb6122acb54cb1#256,
   0xf087f7552cb105023ca304608c2cddf7b0c6eddceaf162b1e340167dcfcb7b12#256,
   0x948b950681c5de09f992a9ecf98a0a50#128, 0#32⟩

private def bug13CtextLit : List (BitVec 8) :=
  [0x12#8, 0xd3#8, 0xdc#8, 0xfb#8, 0xa8#8, 0x39#8, 0xb3#8, 0x9f#8,
   0x40#8, 0xb7#8, 0x6b#8, 0xa6#8, 0x82#8, 0xb2#8, 0x5a#8, 0xd3#8]

private theorem infoPqxdh_eq_pqxdh :
    SignalPqxdh.INFO_PQXDH = toU8 LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes := by
  rw [LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhInfoBytes_eq_ofU8]
  simp only [toU8, ofU8, List.map_map, Function.comp_def]
  induction SignalPqxdh.INFO_PQXDH with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, UInt8.ofBitVec_toBitVec, ← ih]

private theorem bug13Ck0Fast_eq_lit : bug13Ck0Fast = bug13Ck0Lit := by
  dsimp only [bug13Ck0Fast, bug13DrKeyFast, bug13ShaPrims]
  unfold SignalPqxdh.hkdfDerive96Ref; rw [infoPqxdh_eq_pqxdh, realCrypto_F_eq_fast]; rfl_kernel

private theorem bug13Mk_eq_lit : bug13Mk = bug13MkLit := by
  dsimp only [bug13Mk]; rw [bug13Ck0Fast_eq_lit, realCrypto_F_eq_fast]; rfl_kernel

private theorem bug13Ctext_eq_lit : bug13Ctext = bug13CtextLit := by
  dsimp only [bug13Ctext]; rw [bug13Mk_eq_lit]; rfl_kernel

/-- Concrete `rfl_kernel` check: changing byte `0` from `0x44` to `0x4f` breaks the 8-byte
truncated SHA-256 HMAC tag. -/
theorem bug13_clean_verifyMac_false :
    ({ bug13SmCanon with serialized := bug13WireBody }).verifyMacWithAddresses realCrypto.F
      bug13Addrs ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey = false := by
  unfold SignalMessage.verifyMacWithAddresses SignalMessage.verifyMac
  set protoBs := protoSignalCodec.encode bug13ProtoMsg
  set macBs := computeMac realCrypto.F ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
    (0x44#8 :: protoBs)
  have hml : macBs.length = macLength := computeMac_length _ _ _ _ _
  have hwb : bug13WireBody = 0x4f#8 :: (protoBs ++ macBs) := rfl
  have hlen : bug13WireBody.length - macLength = protoBs.length + 1 := by
    rw [hwb, List.length_cons, List.length_append, hml]; omega
  dsimp only
  rw [show bug13WireBody.take (bug13WireBody.length - macLength) = 0x4f#8 :: protoBs by
        rw [hlen, hwb, List.take_succ_cons, List.take_left],
      show bug13WireBody.drop (bug13WireBody.length - macLength) = macBs by
        rw [hlen, hwb, List.drop_succ_cons, List.drop_left]]
  suffices h : (computeMac realCrypto.F ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
      (0x4f#8 :: protoBs) == macBs) = false by rw [h]; rfl
  dsimp only [macBs, protoBs, bug13ProtoMsg]
  rw [bug13Addrs_eq_lit, bug13Mk_eq_lit, bug13Ctext_eq_lit, realCrypto_F_eq_fast]; rfl_kernel

/-! ## 4. Clean Model Rejection vs. Mutated Receive Execution -/

private theorem bug13_tryDecryptFromRecord_eq (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
    (pqr0 : BitVec 256) (ephA : KeyPair) (st1 : List (BitVec 8))
    (hSpqrModel : (pqxdhSpqrSession realPEParams).recv
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug13PqMsg = .ok (st1, none))
    (hSpqrPan : (pqxdhSpqrSession realPEParams).recvPanics
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug13PqMsg = false)
    (ser : List (BitVec 8)) (macOk : Bool)
    (hmac : ({ bug13SmCanon with serialized := ser }).verifyMacWithAddresses realCrypto.F
      bug13Addrs ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey = macOk) :
    let s0 := (((SessionState.new currentVersion ⟨⟨bug13IdAPubFast⟩⟩ ⟨⟨bug13IdBPubFast⟩⟩ pA.1
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
      ⟨bug13SpkPubFast⟩ ⟨bug13Ck0Fast, 0#32⟩).setSenderChain
      ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage
    let ck1 : ChainKey := ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac realCrypto.F bug13Ck0Fast
      CryptoGames.Ratchet.chainKeySeed), 1#32⟩
    let s1 : SessionState Bytes :=
      { s0 with
        receiverChains := [⟨⟨bug13SpkPubFast⟩, some ck1, []⟩]
        pqRatchetState := st1
        pendingPreKey := false }
    SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams) bug13Addrs
      { bug13SmCanon with serialized := ser } .whisper 0#256 s0 =
      if macOk then (.ok bug13Plaintext, s1)
      else (.error (SessionState.recordError .whisper (.invalidMessage .whisper .macFailed)), s0) := by
  intro s0 ck1 s1
  unfold SessionState.tryDecryptFromRecord
  have hver : ¬ (s0.version.toNat ≠ ({ bug13SmCanon with serialized := ser }).messageVersion.toNat) :=
    fun h => h rfl
  simp only [hver, ↓reduceIte]
  unfold SessionState.tryDecryptWithState TripleRatchet.decrypt
  simp only [s0, mut_exec_bind, mut_exec_fromSessionState, mut_exec_onRatchet, mut_exec_get,
    mut_exec_pure, mut_exec_liftE, mut_exec_modify,
    SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
    SessionState.setUnacknowledgedPreKeyMessage, SessionState.clearUnacknowledgedPreKeyMessage,
    TripleRatchet.applyToSessionState, List.nil_append, List.length_singleton,
    show ¬ (CryptoGames.LibsignalSession.maxReceiverChains < 1) from by decide,
    show bug13SmCanon.senderRatchetKey = ⟨bug13SpkPubFast⟩ from rfl,
    show bug13SmCanon.counter = 0#32 from rfl,
    show bug13SmCanon.pqRatchet = bug13PqMsg from rfl,
    show bug13SmCanon.ciphertext = bug13Ctext from rfl,
    mut_exec_ensure0, mut_exec_consume0, hSpqrPan, hSpqrModel, Bool.false_eq_true, ↓reduceIte]
  rw [show (ChainKey.messageKeys realCrypto.F ⟨bug13Ck0Fast, 0#32⟩).generateKeys
        realCrypto.F none = bug13Mk from rfl,
      show SignalMessage.verifyMacWithAddresses realCrypto.F
        { messageVersion := bug13SmCanon.messageVersion
          senderRatchetKey := ⟨bug13SpkPubFast⟩
          counter := 0#32
          previousCounter := bug13SmCanon.previousCounter
          ciphertext := bug13Ctext
          pqRatchet := bug13PqMsg
          addresses := bug13SmCanon.addresses
          serialized := ser }
        bug13Addrs ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey = macOk from hmac]
  cases macOk with
  | false => simp only [Bool.not_false, ↓reduceIte, mut_exec_throw, mut_exec_bind]; rfl
  | true =>
    have haes : aesCbcDecrypt realCrypto.D bug13Mk.cipherKey bug13Mk.iv bug13Ctext = some bug13Plaintext :=
      aesCbcDecrypt_aesCbcEncrypt' aes256Dec_aes256Enc bug13Mk.cipherKey bug13Mk.iv bug13Plaintext
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, haes, mut_exec_modify,
      mut_exec_pure, mut_exec_bind]; rfl

/-- Clean `pqRecvWhisperModel` rejects `bug13WireBody` (`some none`, i.e., `exit 1`). -/
theorem bug13_clean_model_none :
    pqRecvWhisperModel realPEParams bug13StA1 bug13WireBody 0#256 = some none := by
  obtain ⟨pA, pqr0, ephA, _, hparty, _, _, hsess⟩ := bug13_init_spec
  obtain ⟨st1, _, hSpqrModel, hSpqrPan⟩ := bug13_spqr_model_ok pqr0
  unfold pqRecvWhisperModel; rw [bug13_tryFrom_clean]; dsimp only [bug13StA1]
  unfold CryptoVerification.SignalSession.pqxdhSessionDecryptModel
  rw [show (pqxdhSessionParams realPEParams).expectedAddrs bug13GA.party = bug13Addrs by
        rw [hparty]; rfl,
      hsess, bug13_idA_pk_eq_fast, bug13_idB_eq_fast, bug13_spk_eq_fast,
      show realPEParams.C = realCrypto from rfl,
      bug13_tryDecryptFromRecord_eq pA pqr0 ephA st1 hSpqrModel hSpqrPan bug13WireBody false
        bug13_clean_verifyMac_false]
  rfl

/-- Mutated `ratchetDecSignalDom` and `ratchetDecSignalEval` on `bug13SmCanon`: domain holds with
`allowSampleNttExcuse := False` and evaluator returns `.ok (bug13Plaintext, ...)` (`exit 0`). -/
theorem bug13_ratchetDecSignal_dom_and_eval :
    let fs0 := initFsState (cliProcessInputs bug13RecvInp)
    let rName := bytesOfString (partyAddress .B).name
    let rDev := BitVec.ofNat 8 (partyAddress .B).device
    let lName := bytesOfString (partyAddress .A).name
    let lDev := BitVec.ofNat 8 (partyAddress .A).device
    let coinsBs := keyToBytes32 0#256
    ratchetDecSignalDom realCrypto.F realPqxdhPrims.K bug13ProtocolOps bug13StoresSpqrOps
      fs0.entries bug13SmCanon rName rDev lName lDev [] [] [] coinsBs ∧
    ∃ chPeers' chSess',
      ratchetDecSignalEval realCrypto.F realPqxdhPrims.K bug13ProtocolOps bug13StoresSpqrOps
        fs0.entries bug13SmCanon rName rDev lName lDev [] [] [] coinsBs =
        .ok (bug13Plaintext, [], chPeers', chSess') ∧
      LibsignalBinary.Proofs.Cli.MainExecDefs.CommitStoresValid fs0.entries
        { identityOwn := [], identityPeers := chPeers', signed := [], kyberOneTime := [],
          kyberLastResort := [], oneTime := [], sessions := chSess', pubDir := [] } := by
  intro fs0 rName rDev lName lDev coinsBs
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) bug13StA1 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug13_stA1_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨pA, pqr0, ephA, hinit, hparty, _, hce, hsess⟩ := bug13_init_spec
  obtain ⟨st1, hspqr, hSpqrModel, hSpqrPan⟩ := bug13_spqr_model_ok pqr0
  have hR : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      bug13MeA bug13XA bug13GA :=
    reachablePqxdhSessionFor_partyAddress_iff.mpr
      (.initiate bug13X .A bug13MeA bug13BundleB bug13TInit bug13XA bug13GA hinit)
  have hb := reachPqFor_session_clone_bounds hR rfl
  have hparts := sessionDataParts_reachPqFor hR rfl
  set cmd := Cmd.recv (partyAddress .B)
  have hfs0_eq : fs0.entries = (initFsState (cliProcessInputs
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor realPEParams
        (partyAddress .A) (partyAddress .B) bug13StA1 cmd []
        coinsBs (wireWhisper :: bug13WireBody)))).entries := by
    dsimp only [fs0, bug13RecvInp, cmd, coinsBs]; rw [← pqRecvInputsFor_partyAddress]; rfl
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug13StA1)
    (cmd := cmd) (extra := []) (coins := coinsBs) (stdin := wireWhisper :: bug13WireBody)
    hpair (by intro _ h; cases h) (by intro _ h; cases h)
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom
    (cmd := cmd) (extra := []) (coins := coinsBs) (stdin := wireWhisper :: bug13WireBody)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hstores := storesEval_pqInputsFor hpair hdom
    (cmd := cmd) (extra := []) (coins := coinsBs) (stdin := wireWhisper :: bug13WireBody)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hpeer' : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalPeerIdentity fs0.entries [] rName =
      some (some ⟨⟨bug13IdBPubFast⟩⟩) := by
    rw [hfs0_eq, ← bug13_idB_eq_fast]; exact hstores.2.2.2.1
  have hload' : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession sessDec
      fs0.entries [] rName rDev =
      some (some ([], some (.ofSession (pqSessionOf bug13XA bug13GA)))) := by
    rw [hfs0_eq]; exact hload
  set sd0 : ProtoSessionData := .ofSession (pqSessionOf bug13XA bug13GA)
  have htr_false := hlaws.trExtract_false bug13XA bug13GA (reachPqFor_senderChainClamped hR)
  have htr_ok := hlaws.trExtract_ok bug13XA bug13GA
  have hrcs0 : bug13GA.session.receiverChains = [⟨⟨bug13SpkPubFast⟩, some ⟨bug13Ck0Fast, 0#32⟩, []⟩] := by
    rw [hsess, bug13_spk_eq_fast]
    simp [SessionState.setUnacknowledgedPreKeyMessage, SessionState.setSenderChain,
      SessionState.addReceiverChain, SessionState.new, CryptoGames.LibsignalSession.maxReceiverChains]
  have hdl : LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey
      sd0.localIdentityPublic = .ok ⟨⟨bug13IdAPubFast⟩⟩ := by
    have hloc : sd0.localIdentityPublic = (⟨⟨bug13IdAPubFast⟩⟩ : IdentityKey).serialize := by
      dsimp only [sd0, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess, bug13_idA_pk_eq_fast]; rfl
    rw [hloc]; unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.decodeIdentityKey IdentityKey.serialize
    rw [CryptoVerification.LibsignalSession.publicKey_deserialize_serialize]; rfl
  obtain ⟨hrem_ne, hdr⟩ := decodeIdentityKey_ofSession_remote bug13XA bug13GA ⟨⟨bug13IdBPubFast⟩⟩
    (by rw [hsess, bug13_idB_eq_fast]; rfl)
  have hsame_false : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
      ⟨⟨bug13IdAPubFast⟩⟩ lName ⟨⟨bug13IdBPubFast⟩⟩ rName = false := by
    unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
    rw [show ((⟨⟨bug13IdAPubFast⟩⟩ : IdentityKey) == ⟨⟨bug13IdBPubFast⟩⟩) = false by rfl_kernel]; rfl
  have hself_false : ratchetIsSelfSend sd0 lName rName = false := by
    unfold ratchetIsSelfSend; rw [hdl, hrem_ne, hdr]
    simp only [Bool.false_eq_true, ↓reduceIte, hsame_false]
  have hvm_true : bug13SmCanon.verifyMacWithAddresses realCrypto.F
      (LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses
        CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse
        rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32))
      ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey = true := by
    have hser_eq :
        LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses
          CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse
          rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) = bug13Addrs := by
      rw [bug13Addrs_eq_lit]
      unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.serializeProtocolAddresses
        CryptoVerification.LibsignalTripleRatchetRepr.serviceIdParse
      rw [CryptoVerification.LibsignalTripleRatchetRepr.pniPrefix_word]; rfl_kernel
    rw [hser_eq]
    exact verifyMacWithAddresses_new realCrypto.F protoSignalCodec currentVersion bug13Mk.macKey
      bug13Addrs bug13Addrs ⟨bug13SpkPubFast⟩ 0#32 0#32 bug13Ctext ⟨⟨bug13IdBPubFast⟩⟩
      ⟨⟨bug13IdAPubFast⟩⟩ bug13PqMsg (addrsOk_refl _)
  have haes_raw :
      aesCbcDecrypt realCrypto.D bug13Mk.cipherKey bug13Mk.iv bug13Ctext = some bug13Plaintext :=
    aesCbcDecrypt_aesCbcEncrypt' aes256Dec_aes256Enc bug13Mk.cipherKey bug13Mk.iv bug13Plaintext
  have haes_ok :
      aesCbcDecrypt CryptoGames.AES256.aes256Dec
        (CryptoVerification.LibsignalAesCbc.bytesToKey (keyToBytes32 bug13Mk.cipherKey))
        (CryptoGames.CBC.bytesToBlock (CryptoGames.CBC.blockToBytesLE bug13Mk.iv))
        bug13Ctext = some bug13Plaintext := by
    rw [LibsignalBinary.Proofs.Cli.MainBridge5.bytesToKey_keyToBytes32,
      CryptoGames.CBC.bytesToBlock_blockToBytesLE]
    exact haes_raw
  set ck1 : ChainKey :=
    ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac realCrypto.F bug13Ck0Fast
      CryptoGames.Ratchet.chainKeySeed), 1#32⟩
  set tr0 : TripleRatchet (List (BitVec 8)) :=
    { ratchet :=
        { rootKey := pA.1, senderChain := some ⟨ephA, ⟨pA.2, 0#32⟩⟩
          receiverChains := [⟨⟨bug13SpkPubFast⟩, some ⟨bug13Ck0Fast, 0#32⟩, []⟩]
          previousCounter := 0#32
          maxForwardJumps := CryptoGames.LibsignalSession.maxForwardJumps }
      pqrState := (pqxdhSpqrSession realPEParams).init .a2b pqr0
      localIdentityKey := ⟨⟨bug13IdAPubFast⟩⟩, remoteIdentityKey := ⟨⟨bug13IdBPubFast⟩⟩ }
  set rs2 : RatchetState :=
    { tr0.ratchet with receiverChains := [⟨⟨bug13SpkPubFast⟩, some ck1, []⟩] }
  set tr1 : TripleRatchet (List (BitVec 8)) := { tr0 with ratchet := rs2, pqrState := st1 }
  set sd1 : ProtoSessionData :=
    { LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto tr1 sd0 with
      pendingPreKey := none, pendingKyberPreKey := none }
  have htr_eq_false : bug13ProtocolOps.trExtract sd0 false = .ok tr0 := by
    dsimp only [bug13ProtocolOps]
    rw [htr_false, hsess, bug13_idA_pk_eq_fast, bug13_idB_eq_fast, bug13_spk_eq_fast]; rfl
  have htry_val :
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K bug13ProtocolOps sd0 bug13SmCanon
        rName rDev lName lDev coinsBs = .ok (bug13Plaintext, sd1, ⟨⟨bug13IdBPubFast⟩⟩) := by
    unfold evalTryDecryptWithState; dsimp only; rw [hdl, hrem_ne, hdr]
    simp only [Bool.false_eq_true, ↓reduceIte, Except.map]
    rw [hsame_false, htr_eq_false]; dsimp only [tr0]
    have hcmk : bug13ProtocolOps.consumeMkEval =
        (fun F their ck counter msgType r =>
          CryptoGames.LibsignalSession.Mut.exec
            (RatchetState.consumeMessageKey F their ck counter msgType) r) := rfl
    simp only [hcmk, show bug13SmCanon.senderRatchetKey = ⟨bug13SpkPubFast⟩ from rfl,
      show bug13SmCanon.counter = 0#32 from rfl, show bug13SmCanon.pqRatchet = bug13PqMsg from rfl,
      show bug13SmCanon.ciphertext = bug13Ctext from rfl,
      RatchetState.findReceiverChainKey, RatchetState.findReceiverChainIndex,
      List.findIdx?, List.findIdx?.go, beq_self_eq_true, ↓reduceIte, List.getElem?_cons_zero,
      Except.toOption, mut_exec_consume0]
    rw [hspqr]
    dsimp only [bug13ProtocolOps, cliProtocolOps]
    simp only [CryptoVerification.LibsignalSpqrV1.recvKeyToSalt?,
      show LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.evalMkgGenerateKeys realCrypto.F
        (.seed (ChainKey.messageKeys realCrypto.F ⟨bug13Ck0Fast, 0#32⟩)) none = bug13Mk from rfl,
      hvm_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, haes_ok]
    rfl
  have htight0 : TopStateTight realCrypto.F realPqxdhPrims.K
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) := by
    have ht := reachPqFor_topStateTight hR; rw [hsess] at ht; exact ht
  have hser_sd1 : PoolSerializeBounded [] (some sd1) := by
    have htr_inv : ∀ selfS tr, bug13ProtocolOps.trExtract sd0 selfS = .ok tr →
        LibsignalBinary.Proofs.Cli.MainBridge3.RcsSeedInv tr.ratchet.receiverChains ∧
        TopStateTight realCrypto.F realPqxdhPrims.K tr.pqrState := by
      intro selfS tr htr
      obtain ⟨_, hpqr_eq, hrcs_eq, _⟩ := htr_ok selfS tr htr
      refine ⟨⟨by rw [hrcs_eq, hrcs0]; simp, fun rc hrc => ?_⟩,
        by rw [hpqr_eq, hsess]; exact htight0⟩
      rw [hrcs_eq, hrcs0, List.mem_singleton] at hrc
      subst hrc; exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩
    exact hlaws.sessSerBounded_of_bounded [] sd1 (by simp) nofun
      (sessionDataBounded_of_parts (sessionDataParts_ratTryDecrypt hparts htr_inv rfl htry_val))
  set sA1 : SessionState Bytes :=
    { bug13GA.session with
      receiverChains := [⟨⟨bug13SpkPubFast⟩, some ck1, []⟩]
      pqRatchetState := st1, pendingPreKey := false }
  have hsd1_eq : sd1 = .ofSession (pqSessionOf bug13XA { bug13GA with session := sA1 }) := by
    dsimp only [sd1, sd0, tr1, rs2, tr0, sA1, ProtoSessionData.ofSession, pqSessionOf,
      LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyTrProto]
    rw [hsess, bug13_idA_pk_eq_fast, bug13_idB_eq_fast, bug13_spk_eq_fast]; rfl
  have hR1 : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      bug13MeA bug13XA { bug13GA with session := sA1 } := by
    have htf_canon : SignalMessage.tryFrom protoSignalCodec bug13SmCanon.serialized = .ok bug13SmCanon :=
      bug13_tryFrom_of_ver 0x44#8 rfl
    have hrec_eq :
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
          realPEParams (partyAddress .A) (partyAddress .B)).receive bug13GA
          bug13SmCanon.serialized 0#256 =
        some ({ bug13GA with session := sA1 }, 0, 1, bug13Plaintext) := by
      unfold CryptoGames.LibsignalSession.Params.receive
      rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor_partyAddress,
        show (pqxdhSessionParams realPEParams).codec = protoSignalCodec from rfl, htf_canon,
        show (pqxdhSessionParams realPEParams).expectedAddrs bug13GA.party = bug13Addrs by
          rw [hparty]; rfl]
      dsimp only [pqxdhSessionParams]
      have hdec_step :
          SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
            bug13Addrs bug13SmCanon .whisper 0#256 bug13GA.session = (.ok bug13Plaintext, sA1) := by
        have hvm2 : ({ bug13SmCanon with serialized := bug13SmCanon.serialized }).verifyMacWithAddresses
            realCrypto.F bug13Addrs ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey = true :=
          verifyMacWithAddresses_new realCrypto.F protoSignalCodec currentVersion bug13Mk.macKey
            bug13Addrs bug13Addrs ⟨bug13SpkPubFast⟩ 0#32 0#32 bug13Ctext ⟨⟨bug13IdBPubFast⟩⟩
            ⟨⟨bug13IdAPubFast⟩⟩ bug13PqMsg (addrsOk_refl _)
        dsimp only [sA1]; rw [hsess, bug13_idA_pk_eq_fast, bug13_idB_eq_fast, bug13_spk_eq_fast]
        exact bug13_tryDecryptFromRecord_eq pA pqr0 ephA st1 hSpqrModel hSpqrPan
          bug13SmCanon.serialized true hvm2
      rw [show realPEParams.C = realCrypto from rfl, hdec_step]
      have hidx : bug13GA.session.receiverChains.findIdx?
          (·.senderRatchetKey == bug13SmCanon.senderRatchetKey) = some 0 := by
        rw [hrcs0, show bug13SmCanon.senderRatchetKey = ⟨bug13SpkPubFast⟩ from rfl]; simp
      rw [hidx, show bug13SmCanon.counter = 0#32 from rfl]; dsimp only [sA1]; simp [hce]
    exact ReachablePqxdhSessionFor.recv hR
      (by have := reachPqFor_encodeRecord_le_1209331_of_eq hR rfl; omega) hrec_eq
  have hp_len (Q : Party) :
      (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) Q).name).length ≤ 8180 := by
    cases Q <;> decide
  have hsm_ser_len : 8 ≤ bug13SmCanon.serialized.length ∧ bug13SmCanon.serialized.length < 2 ^ 58 := by
    change 8 ≤ (0x44#8 :: protoSignalCodec.encode bug13ProtoMsg ++
        computeMac realCrypto.F ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
          (0x44#8 :: protoSignalCodec.encode bug13ProtoMsg)).length ∧
      (0x44#8 :: protoSignalCodec.encode bug13ProtoMsg ++
        computeMac realCrypto.F ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
          (0x44#8 :: protoSignalCodec.encode bug13ProtoMsg)).length < 2 ^ 58
    have hml : (computeMac realCrypto.F ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
        (0x44#8 :: protoSignalCodec.encode bug13ProtoMsg)).length = 8 := computeMac_length _ _ _ _ _
    have hpl := bug13_proto_len_le
    simp only [List.length_cons, List.length_append, hml]; omega
  have hct_len : bug13SmCanon.ciphertext.length = 16 := bug13Ctext_length
  have hsm_pq : bug13SmCanon.pqRatchet = bug13PqMsg := rfl
  have hdom_dec : ratchetDecSignalDom realCrypto.F realPqxdhPrims.K bug13ProtocolOps
      bug13StoresSpqrOps fs0.entries bug13SmCanon rName rDev lName lDev [] [] [] coinsBs := by
    refine ⟨hp_len .B, hp_len .A,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
      hsm_ser_len.1, hsm_ser_len.2, by rw [hsm_pq]; decide,
      by rw [hct_len]; decide, by rw [hct_len]; omega,
      by rw [hfs0_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by rw [hfs0_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by decide, by decide, fun bs hg hne => by
        rw [hfs0_eq] at hg
        exact sessDeserBounded_pqInputsFor (cmd := cmd) (extra := []) (coins := coinsBs)
          (stdin := wireWhisper :: bug13WireBody) hlaws hpair hdom (by intro _ h; cases h)
          (by intro _ h; cases h) hg hne, ?_⟩
    intro prev curr hls
    change LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession sessDec
      fs0.entries [] rName rDev = some (some (prev, curr)) at hls
    rw [hload'] at hls; simp only [Option.some.injEq, Prod.mk.injEq] at hls
    rcases hls with ⟨rfl, rfl⟩
    refine ⟨rfl, fun sd hsd => ?_⟩
    injection hsd with hsd'; subst hsd'
    refine ⟨hb.1, hb.2.1, hb.2.2.1, trivial, trivial, ?_, ?_⟩
    · intro pt sd'' rik hok
      rw [htry_val] at hok; injection hok with hp'
      rcases Prod.mk.inj hp' with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩; exact hser_sd1
    · intro selfS tr htr
      obtain ⟨hrem_eq, hpqr_eq, hrcs_eq, hmfj⟩ := htr_ok selfS tr htr
      have hrem_tr : tr.remoteIdentityKey = ⟨⟨bug13IdBPubFast⟩⟩ := by
        rw [hsess, bug13_idB_eq_fast] at hrem_eq
        simp only [SessionState.setUnacknowledgedPreKeyMessage, SessionState.setSenderChain,
          SessionState.addReceiverChain, SessionState.new, Option.some.injEq] at hrem_eq
        exact hrem_eq.symm
      have hrcs_val : tr.ratchet.receiverChains =
          [⟨⟨bug13SpkPubFast⟩, some ⟨bug13Ck0Fast, 0#32⟩, []⟩] := hrcs_eq.trans hrcs0
      have hchains : CryptoVerification.SessionModel.ChainsOk tr.ratchet := by
        intro rc hrc; rw [hrcs_val, List.mem_singleton] at hrc; subst hrc
        exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩
      have hpqr_val : tr.pqrState = (pqxdhSpqrSession realPEParams).init .a2b pqr0 := by
        rw [hpqr_eq, hsess]; rfl
      refine ⟨by rw [hrem_ne]; exact Bool.false_ne_true, by rw [hrem_tr]; exact hdr,
        ⟨[⟨⟨bug13SpkPubFast⟩, some ⟨bug13Ck0Fast, 0#32⟩, []⟩], by
          dsimp only [sd0, ProtoSessionData.ofSession, pqSessionOf]; rw [hrcs0]⟩,
        hchains, fun hs => hmfj (by rw [hself_false] at hs; exact hs),
        fun rs1 ck hdh => (chainsOk_of_ratEvalDhRatchetStep hchains hdh).2,
        (by rw [hpqr_val]; have := topStateTight_length_le _ _ htight0; omega),
        (by rw [hpqr_val]; exact htight0), (by rw [hrcs_val]; simp),
        (fun rc hrc => by rw [hrcs_val, List.mem_singleton] at hrc; subst hrc; intro g hg; cases hg),
        (fun _ => by simp [coinsBs, keyToBytes32]),
        Or.inr ⟨by rw [hpqr_val]; exact spqrStateNoEkSentCt1_initA pqr0,
          by rw [hpqr_val, hsm_pq, hspqr]; rfl⟩,
        trivial, trivial, trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  refine ⟨hdom_dec, [(rName, (⟨⟨bug13IdBPubFast⟩⟩ : IdentityKey).publicKey.serialize)],
    [(addressTextBytes rName rDev,
      CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => bug13XA)
        { bug13GA with session := sA1 })], ?_, ?_⟩
  · unfold ratchetDecSignalEval
    have hload_b : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
        bug13StoresSpqrOps.sessDec fs0.entries [] rName rDev =
        some (some ([], some sd0)) := hload'
    rw [hload_b]; dsimp only
    have hsv : sd0.sessionVersion = currentVersion.zeroExtend 32 := by
      dsimp only [sd0, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]; rfl
    rw [show ((if sd0.sessionVersion == 0#32 then 2#32 else sd0.sessionVersion) !=
        bug13SmCanon.messageVersion.zeroExtend 32) = false by
          rw [hsv, show bug13SmCanon.messageVersion = currentVersion from rfl]; rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]; rw [htry_val]; dsimp only; rw [hpeer']; dsimp only
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show bug13StoresSpqrOps.sessEnc [] (some sd1) =
        some (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => bug13XA)
          { bug13GA with session := sA1 }) by
          dsimp only [bug13StoresSpqrOps, cliStoresSpqrOps]; rw [hsd1_eq]; exact hlaws.sessEnc_curr hR1 rfl]
    rfl
  · rw [hfs0_eq]
    exact (commit_peer_session_fsView_for (W := realPEParams)
      (aA := partyAddress .A) (aB := partyAddress .B) (st := bug13StA1)
      (cmd := cmd) (extra := []) (coins := coinsBs) (stdin := wireWhisper :: bug13WireBody) hpair
      (by intro _ h; cases h) (by intro _ h; cases h) ⟨⟨bug13IdBPubFast⟩⟩ bug13XA
      { bug13GA with session := sA1 }
      (by have := reachPqFor_encodeRecord_le_1209331_of_eq (g := { bug13GA with session := sA1 }) hR1 rfl
          unfold Arm64.FS_SAFE_MAX_FILESIZE; omega)).1

/-- Exit-code contradiction (`0 ≠ 1`) separating any mutant `exit 0` outcome from clean
`pqxdhExpectedOutcome` on `bug13RecvInp`. -/
theorem bug13_outcome_ne_clean (outBytes : List (BitVec 8))
    (fsOut : String → Option (List (BitVec 8))) :
    Outcome.exited 0 outBytes fsOut ≠
      pqxdhExpectedOutcome realPEParams bug13RecvInp
        (pqRecvWhisperModel realPEParams bug13StA1 bug13WireBody 0#256) := by
  rw [bug13_clean_model_none]; unfold pqxdhExpectedOutcome observe; intro h; cases h

/-- `wireWhisper :: bug13WireBody` fits comfortably inside `stdinCapBytes`. -/
theorem bug13_stdin_len_le : (wireWhisper :: bug13WireBody).length ≤ stdinCapBytes := by
  change (wireWhisper :: 0x4f#8 :: (protoSignalCodec.encode bug13ProtoMsg ++
      computeMac realCrypto.F ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
        (0x44#8 :: protoSignalCodec.encode bug13ProtoMsg))).length ≤ stdinCapBytes
  have hml : (computeMac realCrypto.F ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
      (0x44#8 :: protoSignalCodec.encode bug13ProtoMsg)).length = macLength :=
    computeMac_length _ _ _ _ _
  have hpl := bug13_proto_len_le
  simp only [List.length_cons, List.length_append, hml]
  have hcap : stdinCapBytes = 1048576 := rfl
  have hm8 : macLength = 8 := rfl
  omega

/-- Complete `cliExecPre` + exit-code separation (`0 ≠ 1`) for `Bug13` under
`cliRunDomWith bug13ProtocolOps bug13Hops` / `cliRunEvalWith bug13ProtocolOps bug13Hops`. -/
theorem bug13_recv_exec_and_ne :
    let cmd : Cmd := .recv (partyAddress .B)
    let stdinBs : List (BitVec 8) := wireWhisper :: bug13WireBody
    let coinsBs : List (BitVec 8) := keyToBytes32 0#256
    let fs0 := initFsState (cliProcessInputs bug13RecvInp)
    cliExecPre (cliRunDomWith bug13ProtocolOps bug13Hops)
      (cliRunEvalWith bug13ProtocolOps bug13Hops) cmd fs0.entries coinsBs stdinBs ∧
    cliExecEval (cliRunEvalWith bug13ProtocolOps bug13Hops) cmd fs0 coinsBs stdinBs ≠
      pqxdhExpectedOutcome realPEParams bug13RecvInp
        (pqRecvWhisperModel realPEParams bug13StA1 bug13WireBody 0#256) := by
  intro cmd stdinBs coinsBs fs0
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) bug13StA1 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug13_stA1_in_domain
  have hfs0_eq : fs0.entries = (initFsState (cliProcessInputs
      (LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor realPEParams
        (partyAddress .A) (partyAddress .B) bug13StA1 cmd [] coinsBs stdinBs))).entries := by
    dsimp only [fs0, bug13RecvInp, cmd, coinsBs, stdinBs]; rw [← pqRecvInputsFor_partyAddress]; rfl
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug13StA1)
    (cmd := cmd) (extra := []) (coins := coinsBs) (stdin := stdinBs)
    hpair (by intro _ h; cases h) (by intro _ h; cases h)
  have hstores := storesEval_pqInputsFor hpair hdom
    (cmd := cmd) (extra := []) (coins := coinsBs) (stdin := stdinBs)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hres_own : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? fs0.entries [] =
      some (bytesOfString (partyAddress .A).name, BitVec.ofNat 8 (partyAddress .A).device) := by
    rw [hfs0_eq]; exact hstores.1
  obtain ⟨hdom_dec, chPeers', chSess', heval_dec, hcommit_ok⟩ := bug13_ratchetDecSignal_dom_and_eval
  have hwin : LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap cmd stdinBs = true := by
    dsimp only [LibsignalBinary.Proofs.Cli.MainBridge8.cmdWithinStdinCap, cmd]
    exact decide_eq_true bug13_stdin_len_le
  have hns : ¬ (LibsignalBinary.Proofs.Cli.MainBridge8.cmdIsSend cmd = true ∧
      maxPlaintextBytes < stdinBs.length) := fun h => Bool.noConfusion h.1
  have hrun_dom :
      cliRunDomWith bug13ProtocolOps bug13Hops fs0.entries
        (LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal cmd
          (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device))
        {} (LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput cmd stdinBs) coinsBs := by
    dsimp only [cliRunDomWith, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
      LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, cmd, stdinBs]
    rw [hres_own]
    refine ⟨by rw [hfs0_eq]; exact hdvr.1 [] nofun, rfl, fun sm hsm => ?_⟩
    dsimp only [bug13ProtocolOps] at hsm; rw [bug13_tryFrom_mutant] at hsm
    injection hsm with hsm'; subst hsm'; exact hdom_dec
  have hrun_eval :
      cliRunEvalWith bug13ProtocolOps bug13Hops fs0.entries
        (LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal cmd
          (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device))
        {} (LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput cmd stdinBs) coinsBs =
      .ok ({ identityOwn := [], identityPeers := chPeers', signed := [], kyberOneTime := [],
             kyberLastResort := [], oneTime := [], sessions := chSess', pubDir := [] },
           bug13Plaintext) := by
    dsimp only [cliRunEvalWith, LibsignalBinary.Proofs.Cli.MainBridge8.cmdToCallVal,
      LibsignalBinary.Proofs.Cli.MainBridge8.cmdEffInput, cmd, stdinBs, wireWhisper,
      bug13Hops, defaultHrmModelOps, LibsignalBinary.Proofs.Cli.MainBridge8.concreteHrmModelOps]
    rw [hres_own]
    simp only [show bug13ProtocolOps.signalMsgTryFromEval bug13WireBody = .ok bug13SmCanon from
      bug13_tryFrom_mutant, fs0, coinsBs, heval_dec]
  obtain ⟨hpre, heval⟩ := LibsignalBinary.Proofs.Cli.MainBridge8.cliExec_valid_of_run
    (rd := cliRunDomWith bug13ProtocolOps bug13Hops)
    (re := cliRunEvalWith bug13ProtocolOps bug13Hops)
    cmd (partyAddress .B) fs0 coinsBs stdinBs
    (validCliAddress_of_pair hpair .B) rfl (by decide) hwin hns hrun_dom
    (fun st' out hok => by
      rw [hrun_eval] at hok; injection hok with hp'; rcases Prod.mk.inj hp' with ⟨rfl, _⟩
      exact hcommit_ok)
  refine ⟨hpre, ?_⟩
  rw [heval, hrun_eval]
  exact bug13_outcome_ne_clean _ _

end BugInjection.Proofs.Computational.Tier1b.Bug13Witness
