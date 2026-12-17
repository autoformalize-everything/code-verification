/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Computational.Tier1b.RoundtripRefute
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps
public import BugInjection.Proofs.Computational.Tier1b.WitnessCommon
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExec -- proof-setup: allow-public-import
public import Computational.Specifications.LibsignalCli.RealUnreachedPrims
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.PqFirstMessageSpqr
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import LibsignalBinary.Proofs.SpqrV1.InitFacts
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.Protocol.BundlePure
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.PoolAlloc3

/-!
# Image-Free Computational Witness for `Synthetic/Bug09` (`synthetic-zero-base-key-pqxdh`)

Constructs a concrete session-free responder `PqParty` (`bug09StB0`) and forged pre-key message
`bug09Msg` with all-zero `baseKey = 0^32`, proving:
1. `bug09KpkSec_terminates`: `Kyber1024DecapsTerminates bug09KpkSec.toList` (all 16 matrix entries
   terminate in 4 SHAKE-128 blocks, certified by `rfl_kernel` with zero `Symbolic` imports).
2. `spqrStateNoEkSentCt1_initB`: fresh `.b2a` `spqrV1Init` states decode to `.noHeaderReceived`,
   discharging `spqr::recv` without `SampleNttExcuseCtx`.
3. `bug09_stB0_in_domain`: `PqxdhPartyInSpecDomain realPEParams bug09StB0`.
4. `bug09_recv_exec_and_ne`: `cliExecPre` holds for `bug09Hops` (with `allowSampleNttExcuse := False`,
   `bug09SpqrRecvTerminates`, and `bug09BobEval`), the mutated `cliExecEval` exits `0` with
   plaintext `[0x42#8]`, and clean `pqRecvPrekeyModel` rejects with `some none` (`exit 1`),
   yielding an unconditional exit-code contradiction (`0 ≠ 1`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.Tier1b.Bug09Witness

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (bytesOfString initFsState)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.MLKEM (
  Kyber1024DecapsTerminates Shake128MatrixTerminates Shake128SeedTerminates
  kyber1024Decaps parseRej12Candidates shake128FirstBlocks
)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519Dh x25519EncPt x25519EncT x25519Ref x25519 decodeU255)
open CryptoGames.LibsignalSession (
  ChainKey Crypto GhostState IdentityKey KeyPair MessageType PrivateKey PublicKey
  RatchetState SessionState ShaCompress SignalMessage SignalProtocolError TripleRatchet
  aesCbcDecrypt aesCbcEncrypt currentVersion initializeRecipientSession maxForwardJumps
  maxReceiverChains rootCreateChain zoom
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator ChainParams Direction PqRatchetState PqRatchetStatePB
  PolynomialDecoder ProtoAuthenticator States V1State Version VersionNegotiationPB
  decodeState initInner pbToPqRatchetState recv spqrAuthApi spqrDeps spqrHkdfWith
  spqrPolyApi spqrV1 spqrV1Init spqrV1Init_eq
)
open CryptoVerification.E2E (
  Bytes LocalIdentity PEParams PreKeyMessageFields RecordExtras
  ResponderPreKeySecrets UnreachedPqxdhPrimitives acceptInput addrsOk_refl
  aesCbcDecrypt_aesCbcEncrypt' djbKey keyPairOf kyberKey modelPrims ofU8
  pqxdhSessionParams pqxdhSpqrSession realUnreachedPrims responderRecordExtras
  rootCreateChain_honest serializedPartyAddresses signalMessage_new_firstMsg_length_lt
  signalWireShort_firstMsg toU8 u8Vec vecU8 wirePrekey
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome PqKyberKey PqParty PqSignedKey PqxdhPartyInSpecDomain
  baseKeysBytes baseKeysFile cliProcessInputs encodeDir fileCapBytes filesOf
  kyberRecordBytes markKyberUsed maxPlaintextBytes observe partyAddress
  pqRecvInputs pqRecvPrekeyModel pqxdhExpectedOutcome preKeysNamedBy
  realCrypto realPEParams realPqxdhPrims signedRecordBytes stdinCapBytes
)
open CryptoVerification.SignalSession.FirstMessage (
  spqrPq_firstMessage_send_recv spqrPq_recvPanics_false_of_recv_ok
)
open CryptoGames.LibsignalSM.Proofs.Correctness (
  KeyPair_generate_publicKey computeMac_length dh_base_ne_zero encT_injective
  tryFrom_new verifyMacWithAddresses_new
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (
  x25519Dh_inj x25519Dh_zero x25519RealizesDh_realCrypto
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (aes256Dec_aes256Enc)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref (x25519Ref_toList)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder (
  x25519Ladder_zero x25519Ref_comm
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (protoSessionNew)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeRecordStructure sessEnc)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  pqxdhDeriveKeys pqxdhDeriveKeys_lengths
)
open BugInjection.Proofs.Computational.Tier1b.SpqrRecvNoDecaps (spqrStateNoEkSentCt1)
open BugInjection.Proofs.Computational.Tier1b.WitnessCommon (
  checkBlocksTerm checkBlocksTerm_sound encodeBytesField_length_le encodeUint32Field_length_le
  handshakeProcessPrekeyEval_responder1 mut_exec_bind mut_exec_fromSessionState mut_exec_get
  mut_exec_liftE mut_exec_modify mut_exec_onRatchet mut_exec_pure mut_exec_set
  pqParty_responder1_in_domain preKeyMessageFields_bytes_length_le realCrypto_x25519_ne_zero
  spqrStateNoEkSentCt1_initB
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps HrmEval)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SessionTargetReady handshakeDecPrekeyDom handshakeDecPrekeyEval handshakeProcessPrekeyEval
)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  serviceIdParse_validCliName validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (dirValidRead_pqInputsFor spkFileBounded_pqInputsFor)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  canonical_bytes_length_le commit_prekey_recv_fsView_for evalLoadSession_pqInputsFor
  evalMarkKyberUsed_pqInputsFor ext_dirValidRead_nil ext_spkFileBounded_nil
  keyToBytes32_bytesToKey32 pksmParse_bounds pksmParse_canonical_bytes
  storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_prekey_of_hrm_for defaultHrmModelOps
  evalTryDecrypt_eq_tryDecryptFromRecord_for sessDeserBounded_pqInputsFor
  sessionTargetReady_of_bobInit_for
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor addrOfParty pqRecvInputsFor pqRecvInputsFor_partyAddress
  pqxdhPartyInSpecDomainFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliProtocolOps cliSpqrInitB2A cliSpqrInitB2A_false_eq cliStoresSpqrOps
)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)

/-! ## 1. Mutated `Pqxdh::accept` Spec & `Bug09` Model Ops -/

/-- Pre-decapsulation guard of `Synthetic/Bug09`'s `<Pqxdh as Handshake>::accept`:
omits `is_canonical()` on `theirEk` and skips zero-output checks on DH2/DH3/DH4. -/
@[expose] def bug09BobPreDecapsOk
    (_ourIk : IdentityKey) (_ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (_theirEk : PublicKey)
    (ctBs : List (BitVec 8)) (_ourOpkKp : Option KeyPair) : Bool :=
  ((x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList !=
    List.replicate 32 0#8) &&
  (ctBs.head? == some 8#8) &&
  (ctBs.length == 1569)

/-- Pure result of `Synthetic/Bug09`'s `<Pqxdh as Handshake>::accept`. Because
`calculate_agreement` fails iff `x25519Ref sk pk = 0^32` and the mutant substitutes
`[0u8; 32]` on DH2/DH3/DH4 errors, each of DH2/DH3/DH4 appends `(x25519Ref _ _).toList`
unconditionally. -/
@[expose] def bug09AcceptEval (F : ShaCompress)
    (kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8))
    (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  let dh1 := (x25519Ref ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
  if dh1 == List.replicate 32 0#8 then .error .invalidKeyAgreement
  else
    let dh2 := (x25519Ref ourIdSk.bytes theirEk.bytes).toList
    let dh3 := (x25519Ref ourSpkKp.privateKey.bytes theirEk.bytes).toList
    let dh4Part : List (BitVec 8) :=
      match ourOpkKp with
      | none => []
      | some opkKp => (x25519Ref opkKp.privateKey.bytes theirEk.bytes).toList
    match ctBs with
    | [] => .error .noKeyTypeIdentifier
    | b0 :: ctRest =>
      if b0 != 8#8 then .error (.badKeyType b0)
      else if ctBs.length != 1569 then .error (.badKeyLength ctBs.length)
      else
        let ss := kyberDecaps kpkSec ctRest
        let secrets := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3 ++ dh4Part ++ ss
        .ok (pqxdhDeriveKeys F secrets)

/-- Pure `ratchet::initialize_bob_session` evaluator parameterized by `acceptEval`. -/
@[expose] def pqxdhBobEvalWith
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (acceptEval : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (_kpkPub kpkSec ctBs : List (BitVec 8))
    (ourOpkKp : Option KeyPair) (selfSess : Bool) (ourRatchetKp : KeyPair) :
    Except SignalProtocolError ProtoSessionData :=
  match acceptEval ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp with
  | .error err => .error err
  | .ok (rk, ck, pqrKey) =>
    let sd0 := protoSessionNew 4#8 ourIk theirIk rk theirEk (spqrInitB2A selfSess pqrKey)
    let newSc : LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData :=
      { senderRatchetKey := ourRatchetKp.publicKey.serialize
        senderRatchetKeyPrivate := ourRatchetKp.privateKey.bytes.toList
        messageKeys := []
        chainKey := some (.ofChainKey ck) }
    .ok { sd0 with senderChain := some newSc }

/-- Pure `initialize_bob_session` evaluator for `Synthetic/Bug09`. -/
@[expose] noncomputable def bug09BobEval :
    IdentityKey → PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → List (BitVec 8) →
      Option KeyPair → Bool → KeyPair →
      Except SignalProtocolError ProtoSessionData :=
  pqxdhBobEvalWith cliSpqrInitB2A (bug09AcceptEval realCrypto.F kyber1024Decaps)

/-- Non-decapsulating, non-panicking `spqr::recv` guard for `Bug09` (discharges `spqr::recv`
without `SampleNttExcuseCtx` and vacates `spqr_recv_panic`). -/
@[expose] def bug09SpqrRecvTerminates (stBs msgBs : List (BitVec 8)) : Prop :=
  spqrStateNoEkSentCt1 realCrypto.F realPqxdhPrims.K stBs ∧
  (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic =
    false

/-- `CliProtocolModelOps` for `Bug09`: disables `SampleNTT` excuses, keeps `verify_mac` enabled,
uses `bug09SpqrRecvTerminates`, and substitutes `bug09BobPreDecapsOk` / `bug09BobEval`. -/
@[expose] noncomputable def bug09ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    allowSampleNttExcuse := False
    spqrRecvTerminates := bug09SpqrRecvTerminates
    bobPreDecapsOk := bug09BobPreDecapsOk
    bobEval := bug09BobEval }

/-- `CliStoresSpqrOps` for `Bug09` (identical to clean `cliStoresSpqrOps`). -/
@[expose] noncomputable def bug09StoresSpqrOps : CliStoresSpqrOps :=
  cliStoresSpqrOps

/-- Closed HRM stack bound for `Bug09`. -/
@[expose] noncomputable def bug09HrmStack : Nat :=
  hrmStackMax bug09ProtocolOps bug09StoresSpqrOps

/-- `CliHrmModelOps` for `Bug09`. -/
@[expose] noncomputable def bug09Hops : CliHrmModelOps :=
  defaultHrmModelOps bug09ProtocolOps bug09StoresSpqrOps bug09HrmStack

/-! ## 2. 4-Block `Kyber1024DecapsTerminates` Certificate for All-Zero `bug09KpkSec` -/

/-- Concrete 3168-byte all-zero Kyber-1024 secret key (`ρ = 0^32`). -/
@[expose] def bug09KpkSec : List.Vector (BitVec 8) 3168 :=
  List.Vector.replicate 3168 0#8

/-- Concrete 1568-byte all-zero Kyber-1024 public key / ciphertext. -/
@[expose] def bug09KpkPub : List.Vector (BitVec 8) 1568 :=
  List.Vector.replicate 1568 0#8

private theorem bug09_mat_4blk_ok :
    (List.range 4).all (fun i =>
      (List.range 4).all (fun j =>
        checkBlocksTerm 4 (List.replicate 32 0#8 ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j]))) =
      true := by
  rfl_kernel

/-- Certifies `Kyber1024DecapsTerminates bug09KpkSec.toList` in 4 SHAKE-128 blocks per entry. -/
theorem bug09KpkSec_terminates : Kyber1024DecapsTerminates bug09KpkSec.toList := by
  have hrho : (bug09KpkSec.toList.drop 3072).take 32 = List.replicate 32 0#8 := by
    simp [bug09KpkSec]
  unfold Kyber1024DecapsTerminates Shake128MatrixTerminates
  rw [hrho]; intro i j hi hj
  have hrow := List.all_eq_true.mp bug09_mat_4blk_ok i (List.mem_range.mpr hi)
  have hent := List.all_eq_true.mp hrow j (List.mem_range.mpr hj)
  rw [show (List.replicate 32 0#8).take 32 = List.replicate 32 0#8 by decide]
  exact checkBlocksTerm_sound (by decide) hent

/-! ## 3. `spqrStateNoEkSentCt1` on Fresh `.b2a` `NoHeaderReceived` SPQR State -/

private theorem x25519Ref_zero (s : List.Vector (BitVec 8) 32) :
    x25519Ref s (List.Vector.replicate 32 0#8) = List.Vector.replicate 32 0#8 := by
  have hdec0 : decodeU255 (List.replicate 32 0#8) = 0 := by decide
  have hnat0 : VerifiedLibraries.Common.natToLeBytes 32 0 = List.replicate 32 0#8 := by decide
  apply List.Vector.eq
  rw [x25519Ref_toList]
  change x25519 s.toList (List.replicate 32 0#8) = List.replicate 32 0#8
  unfold x25519
  rw [hdec0, x25519Ladder_zero, hnat0]

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.kyber1024Decaps
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec CryptoVerification.E2E.fitVec

private def bug09MeA : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 1#8), regId := 1#32 }

private def bug09MeB : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 2#8), regId := 2#32 }

private def bug09SpkPriv : List.Vector (BitVec 8) 32 :=
  clampScalar (List.Vector.replicate 32 3#8)

private def bug09SendSeed : List.Vector (BitVec 8) 64 :=
  ⟨List.replicate 64 0#8, by decide⟩

/-- Concrete unreached PQXDH primitive bundle for `Bug09`. -/
@[expose] noncomputable def bug09X : UnreachedPqxdhPrimitives :=
  realUnreachedPrims (fun _ => (List.replicate 1568 0, List.replicate 3168 0))

/-- Concrete 1-byte forged plaintext `[0x42#8]`. -/
@[expose] def bug09Plaintext : List (BitVec 8) := [0x42#8]

/-- Concrete 32-byte receiver ratchet coins (`0#256`). -/
@[expose] def bug09Rc : BitVec 256 := 0#256

/-- Concrete session-free responder `PqParty` for `Bug09` (with signed pre-key `1` and
last-resort Kyber pre-key `1`). -/
def bug09StB0 : PqParty :=
  { party := .B
    me := bug09MeB
    peerId := none
    session := none
    signed := [(1#32, { priv := bug09SpkPriv, sig := List.Vector.replicate 64 0#8, timestamp := 0#64 })]
    oneTime := []
    kyberOneTime := []
    kyberLastResort := [(1#32, { pub := bug09KpkPub, sec := bug09KpkSec,
                                 sig := List.Vector.replicate 64 0#8, timestamp := 0#64 }, [])] }

theorem bug09_stB0_no_session : bug09StB0.session = none := by rfl

/-- `bug09StB0` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem bug09_stB0_in_domain : PqxdhPartyInSpecDomain realPEParams bug09StB0 :=
  pqParty_responder1_in_domain .B bug09MeB 1#32
    { priv := bug09SpkPriv, sig := List.Vector.replicate 64 0#8, timestamp := 0#64 }
    1#32 { pub := bug09KpkPub, sec := bug09KpkSec, sig := List.Vector.replicate 64 0#8, timestamp := 0#64 }

private noncomputable def bug09IdA : KeyPair := keyPairOf realCrypto bug09MeA.idPriv
private noncomputable def bug09IdB : KeyPair := keyPairOf realCrypto bug09MeB.idPriv
private noncomputable def bug09SpkB : KeyPair := keyPairOf realCrypto bug09SpkPriv

private noncomputable def bug09Secrets : List (BitVec 8) :=
  List.replicate 32 0xff#8 ++
    (x25519Ref bug09SpkB.privateKey.bytes bug09IdA.publicKey.bytes).toList ++
    (x25519Ref bug09IdB.privateKey.bytes (List.Vector.replicate 32 0#8)).toList ++
    (x25519Ref bug09SpkB.privateKey.bytes (List.Vector.replicate 32 0#8)).toList ++
    [] ++
    kyber1024Decaps bug09KpkSec.toList bug09KpkPub.toList

private noncomputable def bug09Derived : List (BitVec 8) × ChainKey × List (BitVec 8) :=
  pqxdhDeriveKeys realCrypto.F bug09Secrets

private noncomputable def bug09Rk0 : BitVec 256 := bytesToKey32 bug09Derived.1
private noncomputable def bug09Ck0 : BitVec 256 := bug09Derived.2.1.key
private noncomputable def bug09Pqr0 : BitVec 256 := bytesToKey32 bug09Derived.2.2

private theorem bug09SpqrWit :
    ∃ stA1 salt pqMsg stB1,
      (pqxdhSpqrSession realPEParams).send
        ((pqxdhSpqrSession realPEParams).init .a2b bug09Pqr0) bug09SendSeed.toList =
        some (stA1, salt, pqMsg) ∧
      pqMsg.length = 37 ∧
      (pqxdhSpqrSession realPEParams).recv
        ((pqxdhSpqrSession realPEParams).init .b2a bug09Pqr0) pqMsg = .ok (stB1, salt) :=
  spqrPq_firstMessage_send_recv realPEParams bug09Pqr0 bug09SendSeed

private noncomputable def bug09Salt1 : Option (List.Vector (BitVec 8) 32) :=
  bug09SpqrWit.choose_spec.choose

private noncomputable def bug09PqMsg1 : Bytes :=
  bug09SpqrWit.choose_spec.choose_spec.choose

private noncomputable def bug09StB1 : Bytes :=
  bug09SpqrWit.choose_spec.choose_spec.choose_spec.choose

private theorem bug09_spqr_spec :
    bug09PqMsg1.length = 37 ∧
    (pqxdhSpqrSession realPEParams).recv
      ((pqxdhSpqrSession realPEParams).init .b2a bug09Pqr0) bug09PqMsg1 =
      .ok (bug09StB1, bug09Salt1) :=
  ⟨bug09SpqrWit.choose_spec.choose_spec.choose_spec.choose_spec.2.1,
   bug09SpqrWit.choose_spec.choose_spec.choose_spec.choose_spec.2.2⟩

private noncomputable def bug09EphA : KeyPair :=
  KeyPair.generate realCrypto 0#256

private noncomputable def bug09PA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey :=
  CryptoGames.Ratchet.rootKdf realCrypto.F bug09Rk0
    (realCrypto.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 0#256))
      (realCrypto.pubKey (clampScalar bug09SpkPriv))).toList

private noncomputable def bug09Mk :=
  ((⟨bug09PA.2, 0#32⟩ : ChainKey).messageKeys realCrypto.F).generateKeys realCrypto.F bug09Salt1

private noncomputable def bug09Ctext : Bytes :=
  aesCbcEncrypt realCrypto.E bug09Mk.cipherKey bug09Mk.iv bug09Plaintext

private noncomputable def bug09InnerSm : SignalMessage :=
  SignalMessage.new realCrypto.F protoSignalCodec currentVersion bug09Mk.macKey
    (serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B)
    bug09EphA.publicKey 0#32 0#32 bug09Ctext
    ⟨bug09IdA.publicKey⟩ ⟨bug09IdB.publicKey⟩ bug09PqMsg1

/-- Concrete forged pre-key message with `baseKey = 0^32`, matching `bug09StB0`'s SPK/KPK IDs
and carrying an inner `SignalMessage` encrypted under Bug09's zero-base-key derived secrets. -/
noncomputable def bug09Msg : PreKeyMessageFields :=
  { regId := bug09MeA.regId
    opkId := none
    spkId := 1#32
    kpkId := 1#32
    kyberCt := bug09KpkPub
    baseKey := List.Vector.replicate 32 0#8
    idPub := bug09IdA.publicKey.bytes
    inner := bug09InnerSm.serialized }

theorem bug09_msg_inner_lt : bug09Msg.inner.length + 2048 < 2 ^ 32 :=
  signalMessage_new_firstMsg_length_lt realCrypto.F
    CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
    bug09Mk.macKey bug09EphA.publicKey realCrypto.E bug09Mk.cipherKey bug09Mk.iv
    bug09Plaintext ⟨bug09IdA.publicKey⟩ ⟨bug09IdB.publicKey⟩ bug09PqMsg1
    (by decide) (by rw [bug09_spqr_spec.1]; decide)

theorem bug09_msg_len_le : (wirePrekey :: bug09Msg.bytes).length ≤ stdinCapBytes := by
  have hsm_le : bug09InnerSm.serialized.length ≤ 400 := by
    dsimp only [bug09InnerSm, SignalMessage.new]
    rw [List.length_append, computeMac_length]
    dsimp only [CryptoGames.LibsignalSession.serializeContent, protoSignalCodec,
      CryptoVerification.LibsignalProtoCodec.encode]
    have hct : bug09Ctext.length ≤ 17 :=
      CryptoVerification.E2E.aesCbcEncrypt_length_le realCrypto.E bug09Mk.cipherKey bug09Mk.iv
        bug09Plaintext
    have := CryptoVerification.E2E.encodeBytesField_addrsE_length_le
      CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
    have := encodeBytesField_length_le 4 bug09Ctext
    have h5 : (CryptoVerification.LibsignalProtoCodec.encodeBytesField 5
        (if bug09PqMsg1.isEmpty then none else some bug09PqMsg1)).length ≤ 57 := by
      split
      · simp [CryptoVerification.LibsignalProtoCodec.encodeBytesField]
      · have := encodeBytesField_length_le 5 bug09PqMsg1; have := bug09_spqr_spec.1; omega
    have := encodeBytesField_length_le 1 bug09EphA.publicKey.serialize
    have : bug09EphA.publicKey.serialize.length = 33 := by simp [PublicKey.serialize]
    have := encodeUint32Field_length_le 2 0#32
    have := encodeUint32Field_length_le 3 0#32
    simp only [List.length_cons, List.length_append, CryptoGames.LibsignalSession.macLength]
    omega
  have hbytes_le := preKeyMessageFields_bytes_length_le bug09Msg (by
    change bug09InnerSm.serialized.length + 2048 < 2 ^ 32; omega)
  have hinner_eq : bug09Msg.inner = bug09InnerSm.serialized := rfl
  rw [hinner_eq] at hbytes_le
  simp only [List.length_cons, stdinCapBytes]; omega

/-- Concrete `recv` inputs for `Bug09` (`bug09StB0` receiving `wirePrekey :: bug09Msg.bytes`). -/
@[expose] noncomputable def bug09RecvInp : Inputs :=
  pqRecvInputs realPEParams bug09StB0 (wirePrekey :: bug09Msg.bytes) bug09Rc

theorem bug09RecvInp_argv :
    bug09RecvInp.argv = (Cmd.recv (partyAddress .A)).argv := by
  rfl

private theorem bug09_tryFrom_inner :
    SignalMessage.tryFrom protoSignalCodec bug09Msg.inner = .ok bug09InnerSm := by
  have hrt := CryptoVerification.LibsignalSession.signalRoundTripShort_proto
    ⟨currentVersion, bug09EphA.publicKey, 0#32, 0#32, bug09PqMsg1,
      serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B⟩
    bug09Ctext
    (signalWireShort_firstMsg CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
      bug09EphA.publicKey realCrypto.E bug09Mk.cipherKey bug09Mk.iv bug09Plaintext bug09PqMsg1
      (by decide) (by rw [bug09_spqr_spec.1]; decide))
  exact tryFrom_new realCrypto.F currentVersion bug09Mk.macKey
    (serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B)
    bug09EphA.publicKey 0#32 0#32 bug09Ctext ⟨bug09IdA.publicKey⟩ ⟨bug09IdB.publicKey⟩
    bug09PqMsg1 hrt

private theorem bug09_dh1_ne_zero :
    (x25519Ref bug09SpkB.privateKey.bytes bug09IdA.publicKey.bytes).toList ≠
      List.replicate 32 0#8 := by
  intro heq
  have h1 := realCrypto_x25519_ne_zero bug09SpkPriv bug09MeA.idPriv
  apply h1
  apply List.Vector.eq
  have hclA : clampScalar bug09MeA.idPriv = bug09MeA.idPriv := by decide
  have hclS : clampScalar bug09SpkPriv = bug09SpkPriv := by decide
  change (x25519Ref (clampScalar bug09SpkPriv)
    (realPEParams.C.pubKey (clampScalar bug09MeA.idPriv))).toList = List.replicate 32 0#8
  rw [hclS, hclA]
  exact heq

/-- Clean `pqRecvPrekeyModel` rejects `bug09Msg` (`some none`, i.e., `exit 1`) because
`x25519Ref idB.sk 0^32 = 0^32`. -/
theorem bug09_clean_model_none :
    pqRecvPrekeyModel bug09X realPEParams bug09StB0 bug09Msg bug09Rc = some none := by
  unfold pqRecvPrekeyModel
  rw [bug09_tryFrom_inner]
  dsimp only [bug09StB0, CryptoVerification.SignalSession.PqParty.trusts, preKeysNamedBy,
    List.lookup]
  rw [show bug09Msg.spkId = 1#32 from rfl, show bug09Msg.opkId = none from rfl,
    show bug09Msg.kpkId = 1#32 from rfl]
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map]
  unfold CryptoVerification.E2E.recvPrekeyState
  rw [bug09_tryFrom_inner]
  rw [show bug09Msg.spkId = 1#32 from rfl, show bug09Msg.kpkId = 1#32 from rfl]
  simp only [ne_eq, not_true_eq_false, or_self, ↓reduceIte]
  have hacc_none :
      SignalPqxdh.Model.acceptKeys (modelPrims bug09X realPEParams)
        (acceptInput realPEParams bug09MeB
          { spkId := 1#32, spkPriv := bug09SpkPriv, kpkId := 1#32,
            kpkPub := bug09KpkPub, kpkSec := bug09KpkSec, opk := none }
          bug09Msg) = none := by
    unfold SignalPqxdh.Model.acceptKeys acceptInput
    have hdh2 : (modelPrims bug09X realPEParams).x25519
        (vecU8 (keyPairOf realPEParams.C bug09MeB.idPriv).privateKey.bytes)
        (vecU8 (List.Vector.replicate 32 0#8)) = List.replicate 32 0 := by
      change vecU8 (x25519Ref
        (clampScalar (u8Vec 32 (vecU8 (keyPairOf realPEParams.C bug09MeB.idPriv).privateKey.bytes)))
        (u8Vec 32 (vecU8 (List.Vector.replicate 32 0#8)))) = List.replicate 32 0
      have hzero_vec : u8Vec 32 (vecU8 (List.Vector.replicate 32 0#8)) =
          List.Vector.replicate 32 0#8 := by
        apply List.Vector.eq
        unfold u8Vec vecU8 CryptoVerification.E2E.fitVec
        decide
      rw [hzero_vec, x25519Ref_zero]
      decide
    dsimp only [bug09Msg]
    have hlen32 (v : List.Vector (BitVec 8) 32) : (vecU8 v).length = 32 := by simp [vecU8, toU8]
    by_cases hcan : (modelPrims bug09X realPEParams).isCanonical
        (vecU8 (List.Vector.replicate 32 0#8)) = true
    · simp only [hcan, hdh2, hlen32, guard, Alternative.failure, bind, pure, Option.bind,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      split_ifs <;> rfl
    · simp only [hcan, hlen32, guard, Alternative.failure, bind, pure, Option.bind,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  rw [hacc_none]

private theorem bug09_tryDecrypt_ok :
    let st0 : SessionState Bytes :=
      initializeRecipientSession (pqxdhSpqrSession realPEParams)
        ⟨bug09IdB.publicKey⟩ ⟨bug09IdA.publicKey⟩ bug09SpkB bug09Rk0 bug09Ck0 bug09Pqr0
    ∃ s', SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParams realPEParams).expectedAddrs .B) bug09InnerSm .preKey bug09Rc st0 =
      (.ok bug09Plaintext, s') := by
  intro st0
  have hXnz : ∀ a b : List.Vector (BitVec 8) 32,
      realCrypto.X (clampScalar a) (realCrypto.pubKey (clampScalar b)) ≠
        List.Vector.replicate 32 0#8 := realCrypto_x25519_ne_zero
  have hXcomm : ∀ a b : List.Vector (BitVec 8) 32,
      realCrypto.X (clampScalar a) (realCrypto.pubKey (clampScalar b)) =
      realCrypto.X (clampScalar b) (realCrypto.pubKey (clampScalar a)) := fun a b => by
    change x25519Ref (clampScalar a) (CryptoGames.RFC7748.x25519PubFromSecretRef (clampScalar b)) =
      x25519Ref (clampScalar b) (CryptoGames.RFC7748.x25519PubFromSecretRef (clampScalar a))
    exact x25519Ref_comm (clampScalar a) (clampScalar b)
  have hrc1 : rootCreateChain realCrypto bug09Rk0 bug09InnerSm.senderRatchetKey
      bug09SpkB.privateKey = .ok (bug09PA.1, ⟨bug09PA.2, 0#32⟩) := by
    change rootCreateChain realCrypto bug09Rk0
      ⟨realCrypto.pubKey (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 0#256))⟩
      ⟨clampScalar bug09SpkPriv⟩ = .ok (bug09PA.1, ⟨bug09PA.2, 0#32⟩)
    rw [rootCreateChain_honest realCrypto hXnz bug09Rk0 bug09SpkPriv
        (CryptoGames.Ratchet.keyToBytesVec32 0#256),
      hXcomm bug09SpkPriv (CryptoGames.Ratchet.keyToBytesVec32 0#256)]
    rfl
  have hrc2 : rootCreateChain realCrypto bug09PA.1 bug09InnerSm.senderRatchetKey
      (KeyPair.generate realCrypto bug09Rc).privateKey =
      .ok (let p := CryptoGames.Ratchet.rootKdf realCrypto.F bug09PA.1
             (realCrypto.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 bug09Rc))
               (realCrypto.pubKey (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 0#256)))).toList
           (p.1, ⟨p.2, 0#32⟩)) := by
    change rootCreateChain realCrypto bug09PA.1
      ⟨realCrypto.pubKey (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 0#256))⟩
      ⟨clampScalar (CryptoGames.Ratchet.keyToBytesVec32 bug09Rc)⟩ = _
    exact rootCreateChain_honest realCrypto hXnz bug09PA.1
      (CryptoGames.Ratchet.keyToBytesVec32 bug09Rc)
      (CryptoGames.Ratchet.keyToBytesVec32 0#256)
  have hmac : bug09InnerSm.verifyMacWithAddresses realCrypto.F
      ((pqxdhSessionParams realPEParams).expectedAddrs .B)
      ⟨bug09IdA.publicKey⟩ ⟨bug09IdB.publicKey⟩ bug09Mk.macKey = true :=
    verifyMacWithAddresses_new realCrypto.F protoSignalCodec currentVersion bug09Mk.macKey
      (serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B)
      (serializedPartyAddresses CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B)
      bug09EphA.publicKey 0#32 0#32 bug09Ctext ⟨bug09IdA.publicKey⟩ ⟨bug09IdB.publicKey⟩
      bug09PqMsg1 (addrsOk_refl _)
  have hcbc : aesCbcDecrypt realCrypto.D bug09Mk.cipherKey bug09Mk.iv bug09InnerSm.ciphertext =
      some bug09Plaintext :=
    aesCbcDecrypt_aesCbcEncrypt' aes256Dec_aes256Enc bug09Mk.cipherKey bug09Mk.iv bug09Plaintext
  have hSpqrRecv := bug09_spqr_spec.2
  have hSpqrRecvPan := spqrPq_recvPanics_false_of_recv_ok realPEParams
    ((pqxdhSpqrSession realPEParams).init .b2a bug09Pqr0) bug09PqMsg1 hSpqrRecv
  have hver : ¬ (st0.version.toNat ≠ bug09InnerSm.messageVersion.toNat) := fun h => h rfl
  have hcnt : ¬ (bug09InnerSm.counter < (0#32 : BitVec 32)) := by
    change ¬ ((0#32 : BitVec 32) < 0#32); decide
  have hsub0 : (bug09InnerSm.counter - 0#32).toNat = 0 := by
    change ((0#32 : BitVec 32) - 0#32).toNat = 0; decide
  have hdrop : (1 - 5 : Nat) = 0 := rfl
  have hnext : (⟨bug09PA.2, 0#32⟩ : ChainKey).nextChainKey realCrypto.F =
      .ok ⟨bytesToKey32 (CryptoGames.Ratchet.chainHmac realCrypto.F bug09PA.2
        CryptoGames.Ratchet.chainKeySeed), 1#32⟩ := rfl
  refine ⟨?_, ?_⟩
  swap
  unfold SessionState.tryDecryptFromRecord
  simp only [hver, ↓reduceIte]
  unfold SessionState.tryDecryptWithState TripleRatchet.decrypt
  simp only [st0, initializeRecipientSession, SessionState.new, SessionState.setSenderChain,
    mut_exec_bind, mut_exec_fromSessionState, mut_exec_onRatchet, mut_exec_get, mut_exec_set,
    mut_exec_modify, mut_exec_pure, mut_exec_liftE,
    RatchetState.ensureReceiverChain, RatchetState.findReceiverChainKey,
    RatchetState.findReceiverChainIndex, RatchetState.dhRatchetStep, RatchetState.takeRootKey,
    RatchetState.evictReceiverChains, maxReceiverChains, RatchetState.consumeMessageKey,
    RatchetState.advanceChain, RatchetState.setReceiverChainKey,
    List.findIdx?, List.findIdx?.go, List.nil_append, List.length_singleton,
    show ∀ (f : RatchetState → BitVec 256 × RatchetState) (s : RatchetState),
      CryptoGames.LibsignalSession.Mut.exec (modifyGet f) s = (.ok (f s).1, (f s).2) from fun _ _ => rfl,
    hrc1, hrc2, hdrop, List.drop_zero, hcnt, hsub0, maxForwardJumps, Nat.not_lt_zero, ↓reduceIte,
    hnext, beq_self_eq_true, List.getElem?_cons_zero, List.set]
  rw [show bug09InnerSm.pqRatchet = bug09PqMsg1 from rfl]
  simp only [hSpqrRecvPan, Bool.false_eq_true, ↓reduceIte, hSpqrRecv, mut_exec_bind, mut_exec_pure]
  dsimp only [bug09Mk] at hmac hcbc
  rw [hmac]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcbc]; rfl

private theorem evalTryDecryptWithState_bug09_eq
    (sd : ProtoSessionData) (sm : SignalMessage) (mt : MessageType)
    (rn : List (BitVec 8)) (rd : BitVec 32) (ln : List (BitVec 8)) (ld : BitVec 32)
    (rc : List (BitVec 8)) :
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
      realCrypto.F realPqxdhPrims.K bug09ProtocolOps sd sm mt rn rd ln ld rc =
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
      realCrypto.F realPqxdhPrims.K cliProtocolOps sd sm mt rn rd ln ld rc := by
  unfold LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
  rfl

private theorem evalDhRatchetStep_bug09_eq
    (rs : RatchetState) (pk : PublicKey) (tape : List (BitVec 8)) :
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep bug09ProtocolOps rs pk tape =
    LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep cliProtocolOps rs pk tape := by
  unfold LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalDhRatchetStep
  rfl

private noncomputable def bug09PeerAddr :=
  addrOfParty (partyAddress .A) (partyAddress .B) bug09StB0.party.other

private noncomputable def bug09MyAddr :=
  addrOfParty (partyAddress .A) (partyAddress .B) bug09StB0.party

private noncomputable def bug09RName : List (BitVec 8) := bytesOfString bug09PeerAddr.name
private noncomputable def bug09RDev : BitVec 8 := BitVec.ofNat 8 bug09PeerAddr.device
private noncomputable def bug09LName : List (BitVec 8) := bytesOfString bug09MyAddr.name
private noncomputable def bug09LDev : BitVec 8 := BitVec.ofNat 8 bug09MyAddr.device

private noncomputable def bug09Entries : Arm64.FsPath → Option Arm64.FsEntry :=
  (initFsState (cliProcessInputs
    (pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B)
      bug09StB0 (wirePrekey :: bug09Msg.bytes) bug09Rc))).entries

private noncomputable def bug09Dk : SignalPqxdh.DRKey :=
  ⟨toU8 bug09Derived.1, toU8 (keyToBytes32 bug09Ck0), toU8 bug09Derived.2.2⟩

private noncomputable def bug09St0 : SessionState Bytes :=
  initializeRecipientSession (pqxdhSpqrSession realPEParams)
    ⟨bug09IdB.publicKey⟩ ⟨bug09IdA.publicKey⟩ bug09SpkB bug09Rk0 bug09Ck0 bug09Pqr0

private noncomputable def bug09X0 : RecordExtras :=
  responderRecordExtras bug09MeB bug09Msg

private noncomputable def bug09G0 : GhostState Bytes :=
  ⟨.B, bug09St0, 1, [1]⟩

private noncomputable def bug09BobSd : ProtoSessionData :=
  ProtoSessionData.ofSession (pqSessionOf bug09X0 bug09G0)

private theorem spqr_recv_isPanic_false_of_v1_ok {stBs msgBs st' : Bytes}
    {salt : Option (List.Vector (BitVec 8) 32)}
    (hok : (pqxdhSpqrSession realPEParams).recv stBs msgBs = .ok (st', salt)) :
    (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic =
      false := by
  change (spqrV1 realCrypto.F realPqxdhPrims.K).recv stBs msgBs = .ok (st', salt) at hok
  rw [CryptoVerification.LibsignalSpqrV1.spqrV1_eq] at hok
  dsimp only [CryptoVerification.LibsignalSpqrV1.toSpqrModel] at hok
  cases hrv : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs with
  | ok _ => rfl
  | error e => cases e <;> rw [hrv] at hok <;> cases hok

private theorem bug09_bob_eq {pm : PreKeySignalMessage}
    (hpm_reg : pm.registrationId = bug09Msg.regId)
    (hpm_bk : pm.baseKey = ⟨bug09Msg.baseKey⟩)
    (hpm_ik : pm.identityKey = ⟨⟨bug09Msg.idPub⟩⟩) :
    ∃ bobSd0, bug09BobEval ⟨bug09IdB.publicKey⟩ bug09IdB.privateKey bug09SpkB
      pm.identityKey pm.baseKey bug09KpkPub.toList bug09KpkSec.toList
      (kyberKey bug09KpkPub) none false bug09SpkB = .ok bobSd0 ∧
    { bobSd0 with remoteRegistrationId := pm.registrationId,
                  localRegistrationId := bug09MeB.regId } = bug09BobSd := by
  have hdk_len := pqxdhDeriveKeys_lengths realCrypto.F bug09Secrets
  have haccept_ok : bug09AcceptEval realCrypto.F kyber1024Decaps bug09IdB.privateKey bug09SpkB
      ⟨bug09IdA.publicKey⟩ ⟨List.Vector.replicate 32 0#8⟩ bug09KpkSec.toList
      (kyberKey bug09KpkPub) none = .ok bug09Derived := by
    unfold bug09AcceptEval kyberKey
    simp only [beq_false_of_ne bug09_dh1_ne_zero, Bool.false_eq_true, ↓reduceIte,
      show ((8#8 : BitVec 8) != 8#8) = false by decide,
      show ((8#8 :: bug09KpkPub.toList).length != 1569) = false by simp]
    unfold bug09Derived bug09Secrets; congr 1
  have h1 : bug09BobEval ⟨bug09IdB.publicKey⟩ bug09IdB.privateKey bug09SpkB
      pm.identityKey pm.baseKey bug09KpkPub.toList bug09KpkSec.toList
      (kyberKey bug09KpkPub) none false bug09SpkB =
      .ok { protoSessionNew 4#8 ⟨bug09IdB.publicKey⟩ ⟨bug09IdA.publicKey⟩
              bug09Derived.1 ⟨List.Vector.replicate 32 0#8⟩
              (cliSpqrInitB2A false bug09Derived.2.2) with
            senderChain := some
              { senderRatchetKey := bug09SpkB.publicKey.serialize
                senderRatchetKeyPrivate := bug09SpkB.privateKey.bytes.toList
                messageKeys := []
                chainKey := some (.ofChainKey bug09Derived.2.1) } } := by
    unfold bug09BobEval; rw [hpm_ik, hpm_bk]; dsimp only [bug09Msg]
    rw [show (⟨bug09IdA.publicKey.bytes⟩ : PublicKey) = bug09IdA.publicKey from rfl]
    exact (fun (d : List (BitVec 8) × ChainKey × List (BitVec 8))
        (h : bug09AcceptEval realCrypto.F kyber1024Decaps bug09IdB.privateKey bug09SpkB
          ⟨bug09IdA.publicKey⟩ ⟨List.Vector.replicate 32 0#8⟩ bug09KpkSec.toList
          (kyberKey bug09KpkPub) none = .ok d) =>
      (by rcases d with ⟨rk, ck, pqrKey⟩; unfold pqxdhBobEvalWith; rw [h] :
        pqxdhBobEvalWith cliSpqrInitB2A (bug09AcceptEval realCrypto.F kyber1024Decaps)
          ⟨bug09IdB.publicKey⟩ bug09IdB.privateKey bug09SpkB ⟨bug09IdA.publicKey⟩
          ⟨List.Vector.replicate 32 0#8⟩ bug09KpkPub.toList bug09KpkSec.toList
          (kyberKey bug09KpkPub) none false bug09SpkB =
          .ok { protoSessionNew 4#8 ⟨bug09IdB.publicKey⟩ ⟨bug09IdA.publicKey⟩
                  d.1 ⟨List.Vector.replicate 32 0#8⟩ (cliSpqrInitB2A false d.2.2) with
                senderChain := some
                  { senderRatchetKey := bug09SpkB.publicKey.serialize
                    senderRatchetKeyPrivate := bug09SpkB.privateKey.bytes.toList
                    messageKeys := []
                    chainKey := some (.ofChainKey d.2.1) } })) bug09Derived haccept_ok
  refine ⟨_, h1, ?_⟩
  rw [hpm_reg, cliSpqrInitB2A_false_eq bug09Derived.2.2]
  dsimp only [bug09BobSd, ProtoSessionData.ofSession, pqSessionOf, bug09X0, bug09G0, bug09St0,
    responderRecordExtras, bug09Msg, bug09MeA, bug09MeB]
  unfold protoSessionNew initializeRecipientSession SessionState.new SessionState.setSenderChain
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData.ofSenderChain
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainKeyData.ofChainKey currentVersion
  simp only [Option.map_some, Option.getD_some, List.map_nil]
  rw [(fun k => (rfl : (pqxdhSpqrSession realPEParams).init .b2a k =
        spqrV1Init realCrypto.F realPqxdhPrims.K .b2a k)) bug09Pqr0,
    show keyToBytes32 bug09Rk0 = bug09Derived.1 from keyToBytes32_bytesToKey32 hdk_len.1,
    show bug09Derived.2.1 = ⟨bug09Ck0, 0#32⟩ by
      have hidx0 : bug09Derived.2.1.index = 0#32 := hdk_len.2.1
      cases hck : bug09Derived.2.1
      dsimp only [bug09Ck0]; rw [hck] at hidx0 ⊢
      exact congrArg (ChainKey.mk _) hidx0,
    show (⟨List.Vector.replicate 32 0#8⟩ : PublicKey).serialize =
      djbKey (List.Vector.replicate 32 0#8) from rfl]
  dsimp only [bug09Pqr0]; rfl

private theorem bug09_hproc_eq {pm : PreKeySignalMessage}
    (hpm_ver : pm.messageVersion = 4#8) (hpm_reg : pm.registrationId = bug09Msg.regId)
    (hpm_opk : pm.preKeyId = bug09Msg.opkId) (hpm_spk : pm.signedPreKeyId = bug09Msg.spkId)
    (hpm_kpk : pm.kyberPayload = some ⟨bug09Msg.kpkId, kyberKey bug09Msg.kyberCt⟩)
    (hpm_bk : pm.baseKey = ⟨bug09Msg.baseKey⟩) (hpm_ik : pm.identityKey = ⟨⟨bug09Msg.idPub⟩⟩) :
    handshakeProcessPrekeyEval bug09ProtocolOps bug09Entries pm bug09RName bug09LName
      [] [] [] [] [] [] none = some ([], bug09BobSd, some (1#32, 1#32), none) := by
  obtain ⟨bobSd0, hbob_ok, hbob_sd⟩ := bug09_bob_eq hpm_reg hpm_bk hpm_ik
  exact handshakeProcessPrekeyEval_responder1 bug09ProtocolOps bug09StB0 bug09_stB0_in_domain
    bug09MeB bug09SpkPriv bug09KpkPub bug09KpkSec bug09IdB bug09SpkB (kyberKey bug09KpkPub)
    bug09Rc (wirePrekey :: bug09Msg.bytes) pm bobSd0 bug09BobSd
    rfl rfl rfl rfl rfl hpm_ver hpm_spk hpm_kpk hpm_opk hbob_ok hbob_sd

private theorem sessionTargetReady_bug09_of_clean
    (sd : ProtoSessionData) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8) (tape : List (BitVec 8))
    (hclean : SessionTargetReady realCrypto.F realPqxdhPrims.K cliProtocolOps sd pm
      rName rDev lName lDev tape)
    (hspqr : ∀ selfS tr, cliProtocolOps.trExtract sd selfS = .ok tr →
      spqrStateNoEkSentCt1
        realCrypto.F realPqxdhPrims.K tr.pqrState ∧
      (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
        tr.pqrState pm.message.pqRatchet).isPanic = false) :
    SessionTargetReady realCrypto.F realPqxdhPrims.K bug09ProtocolOps sd pm
      rName rDev lName lDev tape := by
  obtain ⟨h1, h2, h3, h4, htd, h6, h7a, h7b, h7c⟩ := hclean
  refine ⟨h1, h2, h3, h4, ?_, h6, h7a, h7b, fun pt sd'' hev =>
    h7c pt sd'' ((evalTryDecryptWithState_bug09_eq ..).symm.trans hev)⟩
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := htd
  refine ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, fun selfS tr htr => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, _, c11⟩ := t10 selfS tr htr
  exact ⟨c1, c2, c3, fun rs1 ck hdh =>
      c4 rs1 ck ((evalDhRatchetStep_bug09_eq ..).symm.trans hdh),
    c5, c6, c7, c8, c9, Or.inr (hspqr selfS tr htr), c11⟩

private theorem bug09_hready {pm : PreKeySignalMessage}
    (hparse : CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse bug09Msg.bytes = some pm)
    (hpm_msg : pm.message = bug09InnerSm) :
    SessionTargetReady realCrypto.F realPqxdhPrims.K bug09ProtocolOps bug09BobSd pm
      bug09RName bug09RDev bug09LName bug09LDev (keyToBytes32 bug09Rc) ∧
    (∀ pt sd'',
      LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
        realCrypto.F realPqxdhPrims.K bug09ProtocolOps bug09BobSd pm.message .preKey
        bug09RName (bug09RDev.zeroExtend 32) bug09LName (bug09LDev.zeroExtend 32)
        (keyToBytes32 bug09Rc) = .ok (pt, sd'') →
      LibsignalBinary.Proofs.Cli.MainBridge3.SessionDataBounded sd'') := by
  have hpair := validAddressPair_partyAddress
  have hlaws := cliProtocolFullLawsFor_holds
  have hready_clean := sessionTargetReady_of_bobInit_for hlaws hpair
    (st := bug09StB0)
    (k := { spkId := 1#32, spkPriv := bug09SpkPriv, kpkId := 1#32,
            kpkPub := bug09KpkPub, kpkSec := bug09KpkSec, opk := none })
    (m := bug09Msg) (dk := bug09Dk) (rc := bug09Rc) bug09_msg_len_le hparse
  have hbobSd_eq_clean :
      ProtoSessionData.ofSession (pqSessionOf (responderRecordExtras bug09StB0.me bug09Msg)
        ⟨bug09StB0.party,
         initializeRecipientSession (pqxdhSpqrSession realPEParams)
           ⟨(keyPairOf realCrypto bug09StB0.me.idPriv).publicKey⟩ ⟨⟨bug09Msg.idPub⟩⟩
           (keyPairOf realCrypto bug09SpkPriv)
           (bytesToKey32 (ofU8 bug09Dk.rootKey)) (bytesToKey32 (ofU8 bug09Dk.chainKey))
           (bytesToKey32 (ofU8 bug09Dk.pqrKey)),
         1, [1]⟩) = bug09BobSd := by
    have h1 : ofU8 bug09Dk.rootKey = bug09Derived.1 :=
      LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.ofU8_toU8 _
    have h2 : bytesToKey32 (ofU8 bug09Dk.chainKey) = bug09Ck0 := by
      rw [show ofU8 bug09Dk.chainKey = keyToBytes32 bug09Ck0 from
        LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.ofU8_toU8 _]
      exact LibsignalBinary.Proofs.Cli.MainBridge5.bytesToKey_keyToBytes32 bug09Ck0
    have h3 : ofU8 bug09Dk.pqrKey = bug09Derived.2.2 :=
      LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Phase4RefBridge.ofU8_toU8 _
    rw [h1, h2, h3,
      show bug09StB0.me = bug09MeB from rfl,
      show bug09StB0.party = .B from rfl,
      show (⟨bug09Msg.idPub⟩ : PublicKey) = bug09IdA.publicKey from rfl,
      show keyPairOf realCrypto bug09MeB.idPriv = bug09IdB from rfl,
      show keyPairOf realCrypto bug09SpkPriv = bug09SpkB from rfl,
      show bytesToKey32 bug09Derived.1 = bug09Rk0 from rfl,
      show bytesToKey32 bug09Derived.2.2 = bug09Pqr0 from rfl]
    rfl
  dsimp only at hready_clean
  rw [hbobSd_eq_clean] at hready_clean
  refine ⟨sessionTargetReady_bug09_of_clean bug09BobSd pm bug09RName bug09RDev
      bug09LName bug09LDev (keyToBytes32 bug09Rc) hready_clean.1 ?_,
    fun pt sd'' hev =>
      hready_clean.2 pt sd'' ((evalTryDecryptWithState_bug09_eq ..).symm.trans hev)⟩
  intro selfS tr htr
  have hpqr_tr : tr.pqrState = (pqxdhSpqrSession realPEParams).init .b2a bug09Pqr0 :=
    (hlaws.trExtract_ok bug09X0 bug09G0 selfS tr htr).2.1
  rw [hpqr_tr, hpm_msg]
  refine ⟨spqrStateNoEkSentCt1_initB bug09Pqr0, ?_⟩
  rw [show bug09InnerSm.pqRatchet = bug09PqMsg1 from rfl]
  exact spqr_recv_isPanic_false_of_v1_ok bug09_spqr_spec.2

private theorem bug09_hdom_pk {pm : PreKeySignalMessage}
    (hparse : CryptoVerification.SignalSession.Cli.RunProofs.Pksm.pksmParse bug09Msg.bytes = some pm)
    (hpm_msg : pm.message = bug09InnerSm)
    (hpm_ver : pm.messageVersion = 4#8)
    (hpm_reg : pm.registrationId = bug09Msg.regId)
    (hpm_opk : pm.preKeyId = bug09Msg.opkId)
    (hpm_spk : pm.signedPreKeyId = bug09Msg.spkId)
    (hpm_kpk : pm.kyberPayload = some ⟨bug09Msg.kpkId, kyberKey bug09Msg.kyberCt⟩)
    (hpm_bk : pm.baseKey = ⟨bug09Msg.baseKey⟩)
    (hpm_ik : pm.identityKey = ⟨⟨bug09Msg.idPub⟩⟩) :
    handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K bug09ProtocolOps
      bug09StoresSpqrOps bug09Entries pm bug09RName bug09RDev bug09LName bug09LDev
      [] [] [] [] [] [] [] (keyToBytes32 bug09Rc) := by
  have hpair := validAddressPair_partyAddress
  have hdomFor : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B)
      bug09StB0 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug09_stB0_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  have hstores := storesEval_pqInputsFor hpair hdomFor (cmd := .recv bug09PeerAddr) (extra := [])
    (coins := keyToBytes32 bug09Rc) (stdin := wirePrekey :: bug09Msg.bytes)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hload_none : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
      bug09StoresSpqrOps.sessDec bug09Entries [] bug09RName bug09RDev = some none :=
    evalLoadSession_pqInputsFor hlaws hpair hdomFor (cmd := .recv bug09PeerAddr) (extra := [])
      (coins := keyToBytes32 bug09Rc) (stdin := wirePrekey :: bug09Msg.bytes)
      (by intro _ h; cases h) (by intro _ h; cases h)
  have hproc_eq := bug09_hproc_eq hpm_ver hpm_reg hpm_opk hpm_spk hpm_kpk hpm_bk hpm_ik
  have hready := bug09_hready hparse hpm_msg
  have hcap_val : stdinCapBytes = 1048576 := rfl
  have hp_len (Q : Party) :
      (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) Q).name).length ≤ 8180 := by
    have h36 : (bytesOfString (addrOfParty (partyAddress .A) (partyAddress .B) Q).name).length = 36 := by
      simp [bytesOfString,
        LibsignalBinary.Proofs.Cli.AddressParamDefs.isAciUuid_length
          (validCliAddress_of_pair hpair Q).1]
    omega
  obtain ⟨hser, _, _, h9, hsm_lt, hct_lt, hpq_lt, hkp_lt⟩ := pksmParse_bounds hparse
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug09StB0)
    (cmd := .recv bug09PeerAddr) (extra := []) (coins := keyToBytes32 bug09Rc)
    (stdin := wirePrekey :: bug09Msg.bytes) hpair (by intro _ h; cases h) (by intro _ h; cases h)
  have hspk_b := spkFileBounded_pqInputsFor hpair hdomFor (cmd := .recv bug09PeerAddr) (extra := [])
    (coins := keyToBytes32 bug09Rc) (stdin := wirePrekey :: bug09Msg.bytes)
    (by intro _ h; cases h) (by intro _ h; cases h)
  have hlen_lt := bug09_msg_len_le
  simp only [List.length_cons] at hlen_lt
  refine ⟨hp_len _, hp_len _,
    serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
    serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
    by omega, by omega, by rw [hser]; omega,
    by rw [hser]; unfold VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ; omega,
    by omega, by unfold VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ; omega,
    by rw [hser]; omega,
    fun kp hkp => ⟨by have := hkp_lt kp hkp; omega,
      by have := hkp_lt kp hkp; unfold VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ; omega⟩,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 bug09PeerAddr (validCliAddress_of_pair hpair .A) [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 bug09PeerAddr (validCliAddress_of_pair hpair .A) [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.1 [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.1 [] nofun,
    ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.1 pm.signedPreKeyId [] nofun,
    (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.1 pm.signedPreKeyId),
    fun opkId _ => ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.1 opkId [] nofun,
    fun kp _ => ⟨
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.2.1 kp.preKeyId [] nofun,
      (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.2.1 kp.preKeyId [] nofun),
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.2.2.1 kp.preKeyId [] nofun,
      (ext_spkFileBounded_nil _ _ _).mpr (hspk_b.2.2 kp.preKeyId [] rfl),
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.2.2.2.2.2 kp.preKeyId [] nofun⟩,
    by decide, by decide, by decide, by decide, by decide,
    fun bs hg hne => sessDeserBounded_pqInputsFor hlaws hpair hdomFor
      (cmd := .recv bug09PeerAddr) (extra := []) (coins := keyToBytes32 bug09Rc)
      (stdin := wirePrekey :: bug09Msg.bytes)
      (by intro _ h; cases h) (by intro _ h; cases h) hg hne,
    (fun prev curr hls => by rw [hload_none] at hls; cases hls),
    fun curr hcurr => ?_,
    ⟨Or.inr ?_, by intros; trivial⟩⟩
  · have hcurr_none : curr = none := by
      rw [hload_none] at hcurr
      rcases hcurr with ⟨_, rfl⟩ | ⟨_, hls⟩
      · rfl
      · cases hls
    subst hcurr_none
    refine ⟨hlaws.promoteMatchingBounded_nil none hlaws.archiveCurrBounded_none, ?_, ?_⟩
    · intro matched prev' curr' hpm
      change some (false, [], none) = some (matched, prev', curr') at hpm
      injection hpm with h'; rcases Prod.mk.inj h' with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨rfl, nofun, fun _ => ⟨hlaws.archiveCurrBounded_none, by decide, nofun⟩⟩
    · intro prevFinal sd kyberUsedOpt opkUsedOpt hsome
      rw [hproc_eq] at hsome
      injection hsome with h'; rcases Prod.mk.inj h' with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
      exact ⟨hready.1, fun pt sd'' hev =>
        hlaws.sessSerBounded_of_bounded [] sd'' (Nat.zero_le _) nofun (hready.2 pt sd'' hev),
        Or.inl rfl⟩
  · intro kp kpkRec kpkPub kpkSec hkp hget hkem
    rw [hpm_kpk] at hkp; injection hkp with hkp'; subst hkp'
    dsimp only [bug09Entries, pqRecvInputsFor] at hget
    have hst_k := hstores.2.2.2.2.2.2 1#32
    dsimp only [bug09PeerAddr] at hst_k
    rw [show bug09Msg.kpkId = 1#32 from rfl, hst_k] at hget
    dsimp only [bug09StB0, List.lookup] at hget
    simp only [beq_self_eq_true, Option.map] at hget
    injection hget with hrec; subst hrec
    unfold LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.kemKeyPairOpt kyberKey at hkem
    simp [List.Vector.toList_length] at hkem
    rw [← hkem.2]
    exact bug09KpkSec_terminates

private theorem bug09_htd_eq {pm : PreKeySignalMessage}
    (hpm_msg : pm.message = bug09InnerSm) :
    ∃ s',
      LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
        realCrypto.F realPqxdhPrims.K bug09ProtocolOps bug09BobSd pm.message .preKey
        bug09RName (bug09RDev.zeroExtend 32) bug09LName (bug09LDev.zeroExtend 32)
        (keyToBytes32 bug09Rc) =
      .ok (bug09Plaintext, .ofSession (pqSessionOf bug09X0 { bug09G0 with session := s' })) := by
  have hpair := validAddressPair_partyAddress
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨s', hmod_dec⟩ := bug09_tryDecrypt_ok
  refine ⟨s', ?_⟩
  have hrem0 : bug09G0.session.remoteIdentity = some ⟨bug09IdA.publicKey⟩ := rfl
  have hcl : LibsignalBinary.Proofs.Protocol.TripleRatchet4.SenderChainClamped
      bug09G0.session.senderChain := by
    intro sc hsc
    simp only [bug09G0, bug09St0, initializeRecipientSession, SessionState.setSenderChain,
      Option.some.injEq] at hsc
    subst hsc
    exact LibsignalBinary.Proofs.Protocol.BundlePure.privateKeyClamped_keyPairOf
      realCrypto bug09SpkPriv
  have hver : (if bug09G0.session.sessionVersion == 0#32 then 2#32 else bug09G0.session.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32 := by
    rw [hpm_msg]; rfl
  have htd := (evalTryDecrypt_eq_tryDecryptFromRecord_for hlaws hpair bug09X0 bug09G0 hcl hrem0
    pm.message .preKey bug09Rc hver).1
  rw [evalTryDecryptWithState_bug09_eq]
  rw [hpm_msg] at htd ⊢
  dsimp only [bug09G0] at htd
  have hmod_dec' :
      SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParams realPEParams).expectedAddrs .B) bug09InnerSm .preKey bug09Rc bug09St0 =
      (.ok bug09Plaintext, s') := hmod_dec
  rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor_partyAddress] at htd
  rw [hmod_dec'] at htd; exact htd

/-- Master image-free separation theorem for `Synthetic/Bug09`: `cliExecPre` holds for
`bug09Hops` on `bug09StB0` / `bug09Msg`, the mutated `cliExecEval` exits `0` with `[0x42#8]`,
and clean `pqRecvPrekeyModel` exits `1`. -/
private theorem handshakeDecPrekeyEval_step
    (entries : Arm64.FsPath → Option Arm64.FsEntry) (pm : PreKeySignalMessage)
    (bobSd sd1 : ProtoSessionData) (pt ser : List (BitVec 8))
    (cOt cLr : List (List (BitVec 8) × List (BitVec 8)))
    (hL : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
      bug09StoresSpqrOps.sessDec entries [] bug09RName bug09RDev = some none)
    (hP : handshakeProcessPrekeyEval bug09ProtocolOps entries pm bug09RName bug09LName
      [] [] [] [] [] [] none = some ([], bobSd, some (1#32, 1#32), none))
    (hV : (if (bobSd.sessionVersion == 0#32) = true then 2#32 else bobSd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32)
    (hT : LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0.evalTryDecryptWithState
      realCrypto.F realPqxdhPrims.K bug09ProtocolOps bobSd pm.message .preKey
      bug09RName (BitVec.zeroExtend 32 bug09RDev) bug09LName (BitVec.zeroExtend 32 bug09LDev)
      (keyToBytes32 bug09Rc) = .ok (pt, sd1))
    (hM : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalMarkKyberUsed
      entries [] [] 1#32 1#32 pm.baseKey = (true, cOt, cLr))
    (hS : bug09StoresSpqrOps.sessEnc [] (some sd1) = some ser) :
    handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K bug09ProtocolOps
      bug09StoresSpqrOps entries pm bug09RName bug09RDev bug09LName bug09LDev
      [] [] [] [] [] [] [] (keyToBytes32 bug09Rc) =
      .ok (pt, [], [(bug09RName, pm.identityKey.publicKey.serialize)], cOt, cLr, [],
        [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes bug09RName bug09RDev, ser)]) := by
  unfold handshakeDecPrekeyEval
  rw [hL]; dsimp only; rw [hP]; dsimp only; rw [hV]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [hT]; dsimp only; rw [hM]; dsimp only [↓reduceIte]; rw [hS]; rfl

private theorem match_hrm_commit_ok
    {c1 c2 c3 c4 c5 c6 : List (List (BitVec 8) × List (BitVec 8))} {pt : List (BitVec 8)}
    {e : HrmEval (List (BitVec 8) × List (List (BitVec 8) × List (BitVec 8)) ×
      List (List (BitVec 8) × List (BitVec 8)) × List (List (BitVec 8) × List (BitVec 8)) ×
      List (List (BitVec 8) × List (BitVec 8)) × List (List (BitVec 8) × List (BitVec 8)) ×
      List (List (BitVec 8) × List (BitVec 8)))}
    {st' : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState} {out : List (BitVec 8)}
    (h2 : (match e with
      | .panic => HrmEval.panic | .err => HrmEval.err
      | .ok (pt, c1, c2, c3, c4, c5, c6) =>
        HrmEval.ok ({ identityOwn := c1, identityPeers := c2, kyberOneTime := c3,
                      kyberLastResort := c4, oneTime := c5, sessions := c6 }, pt)) =
      HrmEval.ok (st', out))
    (h1 : e = .ok (pt, c1, c2, c3, c4, c5, c6)) :
    st' = { identityOwn := c1, identityPeers := c2, kyberOneTime := c3,
            kyberLastResort := c4, oneTime := c5, sessions := c6 } := by
  subst h1; injection h2 with hp; exact (Prod.mk.inj hp).1.symm

private theorem cliExecEval_ne_exit1_of_hrm_ok
    {c1 c2 c3 c4 c5 c6 : List (List (BitVec 8) × List (BitVec 8))} {pt : List (BitVec 8)}
    {e : HrmEval (List (BitVec 8) × List (List (BitVec 8) × List (BitVec 8)) ×
      List (List (BitVec 8) × List (BitVec 8)) × List (List (BitVec 8) × List (BitVec 8)) ×
      List (List (BitVec 8) × List (BitVec 8)) × List (List (BitVec 8) × List (BitVec 8)) ×
      List (List (BitVec 8) × List (BitVec 8)))}
    {o : Outcome} {fs0 : Arm64.FsState} {fs_err fs_exp : String → Option (List (BitVec 8))}
    (h1 : o = match e with
      | .panic => .aborted | .err => .exited 1 [] fs_err
      | .ok (pt, c1, c2, c3, c4, c5, c6) =>
        .exited 0 pt (CryptoVerification.SignalSession.fsView
          { entries := LibsignalBinary.Proofs.Cli.MainExecDefs.commitStoresEntries fs0.entries
              { identityOwn := c1, identityPeers := c2, kyberOneTime := c3,
                kyberLastResort := c4, oneTime := c5, sessions := c6 },
            stdin := fs0.stdin, fds := fs0.fds }))
    (h2 : e = .ok (pt, c1, c2, c3, c4, c5, c6)) :
    o ≠ .exited 1 [] fs_exp := by
  subst h2; rw [h1]; intro hEq; injection hEq with hc; exact absurd hc (by decide)

theorem bug09_recv_exec_and_ne :
    let inp := pqRecvInputs realPEParams bug09StB0 (wirePrekey :: bug09Msg.bytes) bug09Rc
    let fs0 := initFsState (cliProcessInputs inp)
    let cmd := Cmd.recv (partyAddress .A)
    cliExecPre (cliRunDom bug09Hops) (cliRunEval bug09Hops) cmd fs0.entries
      (keyToBytes32 bug09Rc) (wirePrekey :: bug09Msg.bytes) ∧
    cliExecEval (cliRunEval bug09Hops) cmd fs0 (keyToBytes32 bug09Rc)
      (wirePrekey :: bug09Msg.bytes) ≠
      pqxdhExpectedOutcome realPEParams inp
        (pqRecvPrekeyModel bug09X realPEParams bug09StB0 bug09Msg bug09Rc) := by
  intro inp fs0 cmd
  have hpair := validAddressPair_partyAddress
  have hdomFor : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) bug09StB0 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug09_stB0_in_domain
  have hinp_eq : inp = pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B)
      bug09StB0 (wirePrekey :: bug09Msg.bytes) bug09Rc :=
    (pqRecvInputsFor_partyAddress realPEParams bug09StB0 (wirePrekey :: bug09Msg.bytes) bug09Rc).symm
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨pm, hparse, _, hpm_msg, _, hpm_ver, hpm_reg, hpm_opk, hpm_spk, hpm_kpk, hpm_bk, hpm_ik⟩ :=
    (pksmParse_canonical_bytes bug09Msg (by have := bug09_msg_inner_lt; omega)).2
      bug09InnerSm bug09_tryFrom_inner
  have hload_none : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
      bug09StoresSpqrOps.sessDec bug09Entries [] bug09RName bug09RDev = some none :=
    evalLoadSession_pqInputsFor hlaws hpair hdomFor (cmd := .recv bug09PeerAddr) (extra := [])
      (coins := keyToBytes32 bug09Rc) (stdin := wirePrekey :: bug09Msg.bytes)
      (by intro _ h; cases h) (by intro _ h; cases h)
  have hproc_eq := bug09_hproc_eq hpm_ver hpm_reg hpm_opk hpm_spk hpm_kpk hpm_bk hpm_ik
  have hready := bug09_hready hparse hpm_msg
  have hdom_pk := bug09_hdom_pk hparse hpm_msg hpm_ver hpm_reg hpm_opk hpm_spk hpm_kpk hpm_bk hpm_ik
  obtain ⟨s', htd_eq⟩ := bug09_htd_eq hpm_msg
  have hmark_eq := evalMarkKyberUsed_pqInputsFor hpair hdomFor (cmd := .recv bug09PeerAddr) (extra := [])
    (coins := keyToBytes32 bug09Rc) (stdin := wirePrekey :: bug09Msg.bytes)
    (by intro _ h; cases h) (by intro _ h; cases h) bug09Msg (by simp [bug09StB0, bug09Msg])
  have hmk_some : markKyberUsed bug09StB0 bug09Msg =
      some ({ bug09StB0 with
        kyberLastResort := [(1#32,
          { pub := bug09KpkPub, sec := bug09KpkSec,
            sig := List.Vector.replicate 64 0#8, timestamp := 0#64 },
          [(1#32, List.Vector.replicate 32 0#8)])] }) := by
    unfold markKyberUsed; dsimp only [bug09StB0, bug09Msg, List.lookup]
    simp only [beq_self_eq_true, List.length_nil, Nat.mul_zero, fileCapBytes,
      show ¬ (0 > 2097152) by decide, List.not_mem_nil, or_self, ↓reduceIte,
      List.map_cons, List.map_nil, List.nil_append]
  rw [hmk_some] at hmark_eq
  rcases hemk : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalMarkKyberUsed bug09Entries [] []
      1#32 1#32 ⟨List.Vector.replicate 32 0#8⟩ with ⟨okB, cOt, cLr⟩
  have hemk' := hemk; dsimp only [bug09Entries, pqRecvInputsFor] at hemk'; dsimp only [bug09PeerAddr] at hmark_eq
  rw [show bug09Msg.kpkId = 1#32 from rfl, show bug09Msg.spkId = 1#32 from rfl,
    show bug09Msg.baseKey = List.Vector.replicate 32 0#8 from rfl, hemk'] at hmark_eq
  obtain ⟨hok_t, hkyb_ch⟩ := hmark_eq; dsimp only at hok_t hkyb_ch; subst hok_t
  set sd'' := ProtoSessionData.ofSession (pqSessionOf bug09X0 { bug09G0 with session := s' })
  set serBs := encodeRecordStructure [] (some sd'')
  have hser_le : serBs.length ≤ Arm64.FS_SAFE_MAX_FILESIZE := by
    have h2cap := (hlaws.sessSerBounded_of_bounded [] sd'' (Nat.zero_le _) nofun
      (hready.2 bug09Plaintext sd'' htd_eq)).2.2.2.1
    unfold LibsignalBinary.Proofs.Protocol.SessionRecord1.FILE_CAP at h2cap
    dsimp only [serBs]; unfold Arm64.FS_SAFE_MAX_FILESIZE; omega
  have hver_sd : (if (bug09BobSd.sessionVersion == 0#32) = true then 2#32 else bug09BobSd.sessionVersion) =
      pm.message.messageVersion.zeroExtend 32 := by rw [hpm_msg]; rfl
  have hemk_pm : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalMarkKyberUsed
      bug09Entries [] [] 1#32 1#32 pm.baseKey = (true, cOt, cLr) := by rw [hpm_bk]; exact hemk
  have heval_ok := handshakeDecPrekeyEval_step bug09Entries pm bug09BobSd sd'' bug09Plaintext serBs
    cOt cLr hload_none hproc_eq hver_sd htd_eq hemk_pm rfl
  have hcom := (commit_prekey_recv_fsView_for (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bug09StB0)
    (coins := keyToBytes32 bug09Rc) (stdin := wirePrekey :: bug09Msg.bytes)
    (cOt := cOt) (cLr := cLr) (idA := pm.identityKey) (x' := bug09X0)
    (g' := { bug09G0 with session := s' }) (serBs := serBs)
    hpair hdomFor hmk_some hkyb_ch (by intro _ h; cases h) hser_le).1
  have hcall := cliExec_prekey_of_hrm_for (pops := bug09ProtocolOps) (sops := bug09StoresSpqrOps)
    (LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitPhys bug09ProtocolOps bug09StoresSpqrOps)
    (LibsignalBinary.Proofs.Cli.HandshakeInitiate0.handshakeInitSlots bug09ProtocolOps bug09StoresSpqrOps)
    (fun n => Nat.max
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeyPhys bug09ProtocolOps bug09StoresSpqrOps n)
      (LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetPhys bug09ProtocolOps bug09StoresSpqrOps n))
    (fun n => Nat.max
      (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0.handshakeDecPrekeySlots bug09ProtocolOps bug09StoresSpqrOps n)
      (LibsignalBinary.Proofs.Cli.RatchetDefs.ratchetSlots bug09ProtocolOps bug09StoresSpqrOps n))
    bug09HrmStack hpair hdomFor bug09Rc bug09_msg_len_le hparse hdom_pk
    (fun st' out hok => by rw [match_hrm_commit_ok hok heval_ok]; exact hcom)
  refine ⟨by dsimp only [fs0, cmd]; rw [hinp_eq]; exact hcall.1, ?_⟩
  dsimp only [fs0, cmd]; rw [bug09_clean_model_none, hinp_eq]
  change _ ≠ Outcome.exited 1 [] _
  exact cliExecEval_ne_exit1_of_hrm_ok hcall.2 heval_ok

end BugInjection.Proofs.Computational.Tier1b.Bug09Witness
