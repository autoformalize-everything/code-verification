/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhSessionModel
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Init
import LibsignalBinary.Proofs.SpqrV1.InitFacts
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
import Computational.Specifications.LibsignalCli.RealUnreachedPrims
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Pow8
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import LibsignalBinary.Proofs.CryptoGames.AEAD.CBCProof.CBCDec
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import LibsignalBinary.Proofs.SpqrV1Sync.Codec.PbState
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a1
import LibsignalBinary.Proofs.Protocol.SessionEncode5a
import LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0

/-!
# Image-Free Whisper `recv` Computational Witness for Synthetic Ratchet-State Mutants

Shared zero-ML-KEM whisper `recv` refutation infrastructure for `Synthetic/Bug12`,
`Synthetic/Bug11`, and `Synthetic/Bug03`:
1. `binaryRefinementRefuted_of_recv_whisper_ne`: single-call Tier 1a refutation carrier.
2. `synSpqrRecv_greater_ok`: zero-ML-KEM `Ordering::Greater` `spqr::recv` evaluation.
3. Concrete valid post-`init` initiator `PqParty` (`synStA1`), peer key `synPeerRk ≠ spkPub`,
   receive coins `synRc`, and valid algebraic `SignalMessage` (`synSm`).
4. Unified `CliHrmModelOps` constructors and session-file separation theorems
   (`bug12_recv_exec_and_ne`, `bug11_recv_exec_and_ne`, `bug03_recv_exec_and_ne`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.SynRatchet.WhisperRefute

open Arm64 (FS_SAFE_MAX_FILESIZE FsPath FsEntry)
open Arm64.Process (ElfImage bytesOfString initFsState)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost)
open CryptoGames (Party)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock bytesToBlock_blockToBytesLE)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.Ratchet (RootKey chainHmac chainKeySeed clampScalar keyToBytesVec32 rootKdf)
open CryptoGames.RFC7748 (x25519Dh x25519EncPt x25519EncT x25519PubFromSecretRef)
open CryptoGames.XEdDSA (realXeddsaSign realXeddsaSignVec)
open CryptoGames.LibsignalSession (
  ChainKey Crypto GhostState IdentityKey KeyPair MessageKeyGenerator MessageKeys MessageType Mut
  PublicKey RatchetState ReceiverChain SessionState ShaCompress SignalMessage Spqr TripleRatchet
  aesCbcDecrypt aesCbcEncrypt currentVersion initializeInitiatorSession liftE maxForwardJumps
  maxReceiverChains rootCreateChain zoom
)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (serviceIdParse uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator Chain Direction MlKem PqRatchetState PqRatchetStatePB SpqrApiResult V1State Version
  VersionNegotiationPB chainFrom chainFromVersionNegotiation chainStartInfo decodeState initInner
  initialState libsignalChainParams libsignalSpqrParams msgPreamble recv recvKeyToSalt? recvPanicsB
  spqrDeps spqrHkdfWith spqrV1 spqrV1Init spqrV1Init_eq spqrV1_eq stateVersion toSpqrModel
)
open CryptoVerification.SpqrV1Sync.Codec (decodeState_spqrDeps_encodeState encodeState_eq_nil)
open CryptoVerification.E2E (
  Bytes LocalIdentity PEParams PreKeyBundleFields RecordExtras ResponderPreKeySecrets
  UnreachedPqxdhPrimitives addrsE_length addrsOk_refl blockLevelPrims djbKey encodeRecordUnderExtras
  fitVec honestBundle initiateInput initiateKemCoins initiateState initiateTapeLen
  initiatorRecordExtras keyPairOf kyberKey modelPrims ofU8 pqxdhSessionParams pqxdhSpqrSession
  realUnreachedPrims rootCreateChain_honest serializedPartyAddresses signalWireShort_firstMsg
  toU8 u8Vec u8Vec_vecU8 vecU8 vecU8_length wireWhisper
)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome PqParty PqxdhPartyInSpecDomain cliProcessInputs cliRun encodeDir fileCapBytes
  filesOf fsView observe partyAddress partyDirs pqRecvInputs pqRecvWhisperModel
  pqxdhExpectedOutcome pqxdhSessionDecryptModel realCrypto realPEParams realPqxdhPrims sessionFile
  stdinCapBytes stdioPaths
)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.LibsignalSession (
  publicKey_deserialize_serialize signalRoundTripShort_proto
)
open CryptoGames.LibsignalSM.Proofs.Correctness (
  KeyPair_generate_publicKey dh_base_ne_zero encT_injective tryFrom_new
  verifyMacWithAddresses_new
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (
  realScalarAdd_len realXeddsaSign_correct
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (aesCbcDecrypt_aes256Enc)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
open LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoChainData ProtoChainKeyData ProtoPendingKyberData ProtoPendingPreKeyData ProtoSessionData
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (nestedMsgFieldLen varintLen_bounds)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a1 (
  SessionDataDeserBounded sessDec_encodeRecordStructure
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeRecordStructure sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionEncode5a (
  currSessionFieldLen encodeRecordStructure_length prevBodySum
)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (FILE_CAP sessDec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey serializeProtocolAddresses
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyTrProto evalMkgGenerateKeys)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  DirValidRead dirGetOpt dirUpsert evalLoadSession evalPeerIdentity
  identitiesDirBytes sessionsDirBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (StoresState addressTextBytes)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  SessionStructureCloneBounded amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
  evalDhRatchetStep evalTryDecryptWithState ratchetIsSelfSend ratchetPhys ratchetSlots ratchetStack
)
open LibsignalBinary.Proofs.Cli.RatchetTryDecrypt0 (evalTryDecryptWithState_ok_trExtract)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (handshakeInitPhys handshakeInitSlots)
open LibsignalBinary.Proofs.Cli.MainDeps (concreteStoresSpqrOps hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  addressFileBytes cliRunDom cliRunEval resolveOwnAddress?
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  CommitStoresValid commitStoresEntries totalStoresEntries
)
open LibsignalBinary.Proofs.Cli.MainBridge1
open LibsignalBinary.Proofs.Cli.MainBridge2
open LibsignalBinary.Proofs.Cli.MainBridge3
open LibsignalBinary.Proofs.Cli.MainBridge5
open LibsignalBinary.Proofs.Cli.MainBridge8
open LibsignalBinary.Proofs.Cli.AddressParamDefs
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open BugInjection.Computational (
  BinaryRefinementRefuted binaryRefinementRefuted_of_not_correct
)

/-! ## 1. Tier 1a Single-Call Whisper `recv` Refutation Carrier -/

/-- A single whisper `recv` execution on a domain-valid `PqParty` with
`(wireWhisper :: c).length ≤ stdinCapBytes` whose `cliRun elf` outcome differs from
`pqxdhExpectedOutcome` unconditionally proves `BinaryRefinementRefuted bytes`. -/
theorem binaryRefinementRefuted_of_recv_whisper_ne {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (c : List (BitVec 8)) (hc : (wireWhisper :: c).length ≤ stdinCapBytes)
    (rc : BitVec 256) {o : Outcome}
    (hRun : cliRun elf (pqRecvInputs realPEParams st (wireWhisper :: c) rc) = some o)
    (hNe : o ≠ pqxdhExpectedOutcome realPEParams
      (pqRecvInputs realPEParams st (wireWhisper :: c) rc)
      (pqRecvWhisperModel realPEParams st c rc)) :
    BinaryRefinementRefuted bytes := by
  refine binaryRefinementRefuted_of_not_correct hParse fun hCorr => ?_
  let dummyX : UnreachedPqxdhPrimitives :=
    { sigPkGen := fun _ => [], sigSign := fun _ _ _ => [],
      scalarMul := fun _ _ => [], scalarAdd := fun _ _ => [],
      kemKeyGen := fun _ => ([], []), pow8 := fun _ => [],
      isValidDhTriple := fun _ _ _ => false }
  have hcLt : c.length < 2 ^ 32 := by
    have : stdinCapBytes < 2 ^ 32 := by decide
    simp only [List.length_cons] at hc; omega
  rcases ((hCorr dummyX).1 st hDom).2.2.1 c rc hcLt with ⟨o', hRun', hEq'⟩ | ⟨hNone, _⟩
  · cases Option.some.inj (hRun'.symm.trans hRun)
    simp only [Nat.not_lt.mpr hc, ↓reduceIte] at hEq'
    exact hNe hEq'
  · rw [hRun] at hNone; cases hNone

/-! ## 2. Zero-ML-KEM `Ordering::Greater` SPQR `recv` Evaluation -/

/-- 3-byte SPQR wire message (`version = 2`, `epoch = 1`, `index = 0`, `remaining = []`)
triggering `spqr::recv`'s `Ordering::Greater` branch with zero ML-KEM operations. -/
@[expose] def synPqMsg : List (BitVec 8) := [2#8, 1#8, 0#8]

/-- Predicate restricting `spqr::recv` to fresh `.a2b` initial states with `synPqMsg`. -/
@[expose] def synSpqrRecvGreater (stBs msgBs : List (BitVec 8)) : Prop :=
  ∃ pqr0 : BitVec 256,
    stBs = (pqxdhSpqrSession realPEParams).init .a2b pqr0 ∧ msgBs = synPqMsg

@[expose] def initVnA (ak : Bytes) : VersionNegotiationPB :=
  { authKey := ak, direction := 0#32, minVersion := 1#32,
    chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }

@[expose] def initPbA (ak rk mk : Bytes) : PqRatchetStatePB V1State :=
  { inner := some { innerState := some (.keysUnsampled
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) }
    versionNegotiation := some (initVnA ak)
    chain := none }

private theorem synSpqrInitA_eq (pqr0 : BitVec 256) :
    let ak := keyToBytes32 pqr0
    let auth0 := Authenticator.new realCrypto.F ak 1#64
    (pqxdhSpqrSession realPEParams).init .a2b pqr0 =
      (spqrDeps realCrypto.F realPqxdhPrims.K).encodeState
        (initPbA ak auth0.rootKey auth0.macKey) := by
  intro ak auth0
  obtain ⟨st, hok, hinit, _⟩ := spqrV1Init_eq realCrypto.F realPqxdhPrims.K .a2b pqr0
  change spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqr0 = _
  rw [hinit]
  dsimp only [initialState,
    libsignalSpqrParams,
    libsignalChainParams,
    SpqrApiResult.ofPanic,
    Direction.ofSpqrDirection, Bind.bind, Except.bind] at hok
  have hInnerA : initInner (spqrDeps realCrypto.F realPqxdhPrims.K) .v1 .a2b ak =
      .ok (some { innerState := some (.keysUnsampled
        { uc := some { epoch := 1#64,
                       auth := some { rootKey := auth0.rootKey,
                                      macKey := auth0.macKey } } }) }) := rfl
  rw [hInnerA] at hok; exact (Except.ok.inj hok).symm

/-- Resulting serialized SPQR state after receiving `synPqMsg` on fresh `.a2b` state `pqr0`. -/
@[expose] noncomputable def synSpqrAfterState (pqr0 : BitVec 256) : Bytes :=
  let ak := keyToBytes32 pqr0
  let auth0 := Authenticator.new realCrypto.F ak 1#64
  let pb0 := initPbA ak auth0.rootKey auth0.macKey
  let genr8r := spqrHkdfWith realCrypto.F (List.replicate 32 0#8) ak
    chainStartInfo 96
  let ch0 : Chain :=
    { dir := .a2b, currentEpoch := 0#64, sendEpoch := 0#64
      links := [{ send := Chain.cedForDirection genr8r .a2b
                  recv := Chain.cedForDirection genr8r .b2a }]
      nextRoot := genr8r.take 32, params := { maxJump := 0#32, maxOooKeys := 0#32 } }
  (spqrDeps realCrypto.F realPqxdhPrims.K).encodeState
    { chain := some ch0.intoPb, versionNegotiation := pb0.versionNegotiation, inner := pb0.inner }

private theorem synSpqrInitA_lt64 (pqr0 : BitVec 256) :
    ((pqxdhSpqrSession realPEParams).init .a2b pqr0).length < 2 ^ 64 :=
  Nat.lt_of_le_of_lt
    (topStateTight_length_le _ _ (topStateTight_init realCrypto.F realPqxdhPrims.K .a2b pqr0))
    (by decide)

/-- Exact zero-ML-KEM evaluation of `spqr::recv` on fresh `.a2b` initial state with `synPqMsg`. -/
theorem synSpqrRecv_greater_ok (pqr0 : BitVec 256) :
    recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) synPqMsg =
      .ok { key := some [], state := synSpqrAfterState pqr0 } := by
  have hlt := synSpqrInitA_lt64 pqr0
  have hdec : decodeState (spqrDeps realCrypto.F realPqxdhPrims.K)
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) =
      .ok (initPbA (keyToBytes32 pqr0)
        (Authenticator.new realCrypto.F (keyToBytes32 pqr0) 1#64).rootKey
        (Authenticator.new realCrypto.F (keyToBytes32 pqr0) 1#64).macKey) := by
    rw [synSpqrInitA_eq] at hlt ⊢
    exact decodeState_spqrDeps_encodeState _ _ _ hlt
  have hpre : msgPreamble synPqMsg =
      .ok { version := 2#8, epoch := 1#64, index := 0#32, remaining := [] } := rfl
  have hch : chainFrom (spqrHkdfWith realCrypto.F) none (some (initVnA (keyToBytes32 pqr0))) =
      Chain.new (spqrHkdfWith realCrypto.F) (keyToBytes32 pqr0) .a2b
        { maxJump := 0#32, maxOooKeys := 0#32 } := by
    unfold chainFrom chainFromVersionNegotiation initVnA
    have hdir : Direction.fromI32? 0#32 = some .a2b := rfl
    simp only [hdir]; rfl
  unfold recv
  simp only [Bind.bind, Except.bind, hpre, SpqrApiResult.ofError,
    hdec, initPbA, stateVersion,
    Version.toU8, initVnA,
    show (2#8 != (1#8 : BitVec 8)) = true from rfl,
    show (1#8 == (0#8 : BitVec 8)) = false from rfl,
    show ((2#8 : BitVec 8) > 1#8) from by decide,
    Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  change (match SpqrApiResult.ofError
      (chainFrom (spqrHkdfWith realCrypto.F) none (some (initVnA (keyToBytes32 pqr0)))) with
    | Except.ok chain0 => _ | Except.error e => Except.error e) = _
  rw [hch]; rfl

private theorem synSpqrInitA_len_ne_zero (pqr0 : BitVec 256) :
    ((pqxdhSpqrSession realPEParams).init .a2b pqr0).length ≠ 0 := by
  intro hlen
  have hnil := List.eq_nil_of_length_eq_zero hlen
  have hlt := synSpqrInitA_lt64 pqr0
  rw [synSpqrInitA_eq] at hnil hlt
  cases congrArg PqRatchetState.versionNegotiation (encodeState_eq_nil _ hlt hnil)

/-- `synSpqrRecvGreater` implies `recv` never panics. -/
theorem synSpqrRecvGreater_not_panic {stBs msgBs : Bytes} (h : synSpqrRecvGreater stBs msgBs) :
    (recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) stBs msgBs).isPanic =
      false := by
  rcases h with ⟨pqr0, rfl, rfl⟩; rw [synSpqrRecv_greater_ok pqr0]; rfl

/-! ## 3. Shared Post-`init` Initiator State & Algebraic Whisper Witness -/

private theorem realCrypto_x25519_ne_zero (a b : List.Vector (BitVec 8) 32) :
    realPEParams.C.X (clampScalar a) (realPEParams.C.pubKey (clampScalar b)) ≠
      List.Vector.replicate 32 0#8 := by
  intro heq
  let kA := bytesToKey32 (clampScalar a).toList
  let kB := bytesToKey32 b.toList
  have hX := x25519RealizesDh_realCrypto
  have hkv (v : List.Vector (BitVec 8) 32) :
      keyToBytesVec32 (bytesToKey32 v.toList) = v :=
    List.Vector.eq _ _ (keyToBytes32_bytesToKey32 v.2)
  have hvec32 (v : List.Vector (BitVec 8) 32) :
      CryptoGames.Ratchet.LibsignalInst.vec32 v.toList = v := by
    apply List.Vector.eq; apply List.ext_getElem <;> simp [CryptoGames.Ratchet.LibsignalInst.vec32]
  have hpub : realPEParams.C.pubKey (clampScalar b) =
      (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := by
    have h1 := KeyPair_generate_publicKey hX kB
    change (⟨realPEParams.C.pubKey
      (clampScalar (keyToBytesVec32 kB))⟩ : PublicKey) = _ at h1
    rw [hkv b] at h1; exact congrArg PublicKey.bytes h1
  have hdh : realPEParams.C.X (clampScalar a)
        (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes =
      (x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base))).bytes := by
    have hka : CryptoGames.Ratchet.LibsignalInst.vec32 (keyToBytes32 kA) = clampScalar a := by
      dsimp only [kA]
      rw [show keyToBytes32 (bytesToKey32 (clampScalar a).toList) = (clampScalar a).toList from
        keyToBytes32_bytesToKey32 (clampScalar a).2]
      exact hvec32 (clampScalar a)
    have hkb : CryptoGames.Ratchet.LibsignalInst.vec32
        (x25519EncPt (x25519Dh.dh kB x25519Dh.base)) =
        (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := hvec32 _
    apply List.Vector.eq; rw [← hka, ← hkb, hX.1.hook kA (x25519Dh.dh kB x25519Dh.base)]; rfl
  rw [hpub, hdh] at heq
  have hzero : x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base)) = x25519EncT 0 :=
    congrArg PublicKey.mk heq
  have h0 := encT_injective hX hzero
  rw [← x25519Dh_zero kA] at h0
  exact dh_base_ne_zero hX kB (x25519Dh_inj kA h0)

/-- For every target `pk`, there exists a 256-bit seed whose generated X25519 public key differs
from `pk` (each X25519 base-point fiber has cardinality `≤ 64 < 2^256`). -/
theorem exists_keyPair_pub_ne (pk : PublicKey) :
    ∃ w : BitVec 256, (KeyPair.generate realCrypto w).publicKey ≠ pk := by
  by_cases hex : ∃ w0 : BitVec 256, (KeyPair.generate realCrypto w0).publicKey = pk
  · obtain ⟨w0, hw0⟩ := hex
    set Q := x25519Dh.dh w0 x25519Dh.base
    have hpkQ : pk = x25519EncT Q :=
      hw0.symm.trans (KeyPair_generate_publicKey x25519RealizesDh_realCrypto w0)
    set S := Finset.univ.filter (fun w : BitVec 256 => x25519Dh.dh w x25519Dh.base = Q)
    have hlt : S.card < (Finset.univ : Finset (BitVec 256)).card := by
      have hle := x25519Dh_base_fiber_card Q
      have huniv : (Finset.univ : Finset (BitVec 256)).card = 2 ^ 256 := Fintype.card_bitVec 256
      have h64 : 64 < 2 ^ 256 := by decide
      dsimp only [S]; rw [huniv]; omega
    have hex_not : ∃ w : BitVec 256, w ∉ S := by
      by_contra hall; push Not at hall
      rw [Finset.eq_univ_iff_forall.mpr hall] at hlt; exact lt_irrefl _ hlt
    obtain ⟨w, hw⟩ := hex_not
    refine ⟨w, fun heq => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩)⟩
    have hkw : (KeyPair.generate realCrypto w).publicKey = x25519EncT (x25519Dh.dh w x25519Dh.base) :=
      KeyPair_generate_publicKey x25519RealizesDh_realCrypto w
    rw [hkw, hpkQ] at heq; exact encT_injective x25519RealizesDh_realCrypto heq
  · push Not at hex; exact ⟨0#256, hex 0#256⟩

private theorem realXeddsaSign_len64 (sk m r : List UInt8) :
    (realXeddsaSign sk m r).length = 64 := by
  have hcomp : ∀ pt, (CryptoGames.XEdDSA.realXeddsaPrims.compress pt).length = 32 := fun pt => by
    change ((VerifiedLibraries.Common.encodeEd pt).map UInt8.ofBitVec).length = 32
    simp [VerifiedLibraries.Common.encodeEd, VerifiedLibraries.Common.natToLeBytes]
  have hadd : ∀ a b, (CryptoGames.XEdDSA.realXeddsaPrims.scalarAdd a b).length = 32 := realScalarAdd_len
  unfold realXeddsaSign; dsimp only; simp [hcomp, hadd]

private theorem vecU8_u8Vec_of_len {n : Nat} {bs : List UInt8} (h : bs.length = n) :
    vecU8 (u8Vec n bs) = bs := by
  have hlen : (ofU8 bs).length = n := by simp [h]
  simp [vecU8, u8Vec, fitVec, List.Vector.toList, hlen]

private theorem vecU8_realXeddsaSignVec (sk : List.Vector (BitVec 8) 32) (m : List (BitVec 8))
    (r : List.Vector (BitVec 8) 64) :
    vecU8 (realXeddsaSignVec sk m r) =
      realXeddsaSign (vecU8 sk) (toU8 m) (vecU8 r) :=
  vecU8_u8Vec_of_len (realXeddsaSign_len64 _ _ _)

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref x25519PubFromSecretRef
  realXeddsaSign CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec fitVec

private def synMeA : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 1#8), regId := 1#32 }
private def synMeB : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 2#8), regId := 2#32 }
private def synKlrPub : List.Vector (BitVec 8) 1568 := List.Vector.replicate 1568 0#8
private def synKlrSec : List.Vector (BitVec 8) 3168 := List.Vector.replicate 3168 0#8
private def synSpkPriv : List.Vector (BitVec 8) 32 := clampScalar (List.Vector.replicate 32 3#8)
private def synKB : ResponderPreKeySecrets :=
  { spkId := 1#32, spkPriv := synSpkPriv, kpkId := 1#32,
    kpkPub := synKlrPub, kpkSec := synKlrSec, opk := none }
private def synTInit : List.Vector (BitVec 8) initiateTapeLen :=
  List.Vector.replicate initiateTapeLen 0#8
private noncomputable def synX : UnreachedPqxdhPrimitives :=
  realUnreachedPrims (fun _ => (List.replicate 1568 0, List.replicate 3168 0))
private noncomputable def synSpkSig : List.Vector (BitVec 8) 64 :=
  realXeddsaSignVec synMeB.idPriv
    (djbKey (keyPairOf realPEParams.C synSpkPriv).publicKey.bytes) (List.Vector.replicate 64 0#8)
private noncomputable def synKlrSig : List.Vector (BitVec 8) 64 :=
  realXeddsaSignVec synMeB.idPriv
    (kyberKey synKlrPub) (List.Vector.replicate 64 0#8)
private noncomputable def synBundleB : PreKeyBundleFields :=
  honestBundle realPEParams.C synMeB synKB synSpkSig synKlrSig
private def synCoinsA : BitVec 256 := bytesToKey32 ((synTInit.toList.drop 160).take 32)
private noncomputable def synEphA : KeyPair := KeyPair.generate realPEParams.C synCoinsA

private structure SynInitWitness where
  xA : RecordExtras
  gA : GhostState Bytes
  pA : RootKey × CryptoGames.Ratchet.ChainKey
  ck0 : BitVec 256
  pqr0 : BitVec 256

private theorem initiateKeys_some_of (P : SignalPqxdh.Primitives)
    (inp : SignalPqxdh.InitiateKeysInput) (htr : inp.trustedPeer = true)
    (hs1 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeEC inp.bundle.spkB) inp.bundle.spkSig = true)
    (hs2 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB) inp.bundle.pqspkSig = true)
    (ss ct : List UInt8) (henc : P.kemEncaps inp.bundle.pqspkB inp.kemCoins = some (ss, ct))
    (hdh1 : (P.x25519 inp.ikASk inp.bundle.spkB != List.replicate 32 0) = true)
    (hdh2 : (P.x25519 inp.ekASk inp.bundle.ikB != List.replicate 32 0) = true)
    (hdh3 : (P.x25519 inp.ekASk inp.bundle.spkB != List.replicate 32 0) = true)
    (hopk : inp.bundle.opkB? = none) :
    ∃ dk hdr, SignalPqxdh.Model.initiateKeys P inp = some (dk, hdr) := by
  unfold SignalPqxdh.Model.initiateKeys
  simp only [htr, hs1, hs2, henc, hdh1, hdh2, hdh3, hopk, Option.map_none,
    SignalPqxdh.dhOptNonZero, bind, Option.bind, guard, Pure.pure, ↓reduceIte]
  exact ⟨_, _, rfl⟩

private theorem initiateState_of_eq (X : UnreachedPqxdhPrimitives) (W : PEParams) (P : Party)
    (me : LocalIdentity) (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen)
    (dk : SignalPqxdh.DRKey) (hdr : SignalPqxdh.HandshakeHdr) (st : SessionState Bytes)
    (hIK : SignalPqxdh.Model.initiateKeys (modelPrims X W) (initiateInput W me b t) = some (dk, hdr))
    (hInit : initializeInitiatorSession W.C (pqxdhSpqrSession W)
      ⟨(keyPairOf W.C me.idPriv).publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
      (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey))
      (bytesToKey32 (ofU8 dk.pqrKey)) (bytesToKey32 ((t.toList.drop 160).take 32)) = .ok st) :
    initiateState X W P me b t =
      some (initiatorRecordExtras me b ⟨u8Vec 32 hdr.ekAPk⟩ (u8Vec 1568 hdr.kemCt),
        ⟨P, st.setUnacknowledgedPreKeyMessage, 0, [0]⟩) := by
  unfold initiateState; rw [hIK]; dsimp only; rw [hInit]

private theorem initializeInitiatorSession_honest
    (idA idB : IdentityKey) (spkPriv : List.Vector (BitVec 8) 32)
    (rk0 ck0 pqr0 coinsA : BitVec 256) :
    let ephA := KeyPair.generate realPEParams.C coinsA
    let spkPub : PublicKey := (keyPairOf realPEParams.C spkPriv).publicKey
    let pA := rootKdf realPEParams.C.F rk0
      (realPEParams.C.X (clampScalar (keyToBytesVec32 coinsA))
        (realPEParams.C.pubKey (clampScalar spkPriv))).toList
    initializeInitiatorSession realPEParams.C (pqxdhSpqrSession realPEParams)
        idA idB spkPub rk0 ck0 pqr0 coinsA =
      .ok (((SessionState.new currentVersion idA idB pA.1
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
        spkPub ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩) := by
  dsimp only [initializeInitiatorSession, KeyPair.generate, keyPairOf]
  rw [rootCreateChain_honest realPEParams.C realCrypto_x25519_ne_zero rk0
    (keyToBytesVec32 coinsA) spkPriv]; rfl

private noncomputable abbrev synInitSession (pA : RootKey × CryptoGames.Ratchet.ChainKey)
    (ck0 pqr0 : BitVec 256) : SessionState Bytes :=
  (((SessionState.new currentVersion
      ⟨(keyPairOf realPEParams.C synMeA.idPriv).publicKey⟩ ⟨⟨synBundleB.idPub⟩⟩ pA.1
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
    ⟨synBundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain synEphA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage

private theorem syn_initiateState_some :
    ∃ w : SynInitWitness,
      initiateState synX realPEParams .A synMeA synBundleB synTInit = some (w.xA, w.gA) ∧
      w.gA.party = .A ∧ w.gA.epoch = 0 ∧
      w.gA.session = synInitSession w.pA w.ck0 w.pqr0 ∧
      (∃ kp, w.xA.kyber = some kp ∧ kp.ciphertext.length = 1569) := by
  have hsigs : synBundleB.signaturesVerify synX realPEParams = true := by
    have hik_pk : vecU8 (keyPairOf realPEParams.C synMeB.idPriv).publicKey.bytes =
        synX.sigPkGen (vecU8 synMeB.idPriv) := by
      change vecU8 (x25519PubFromSecretRef (clampScalar synMeB.idPriv)) =
        vecU8 (x25519PubFromSecretRef
          (clampScalar (u8Vec 32 (vecU8 synMeB.idPriv))))
      rw [u8Vec_vecU8]
    unfold PreKeyBundleFields.signaturesVerify; rw [Bool.and_eq_true]
    dsimp only [synBundleB, honestBundle, synKB, synSpkSig, synKlrSig, initiateInput]
    rw [vecU8_realXeddsaSignVec, vecU8_realXeddsaSignVec, hik_pk]
    exact ⟨realXeddsaSign_correct _ _ _ _, realXeddsaSign_correct _ _ _ _⟩
  have hIK_ex : ∃ dk hdr, SignalPqxdh.Model.initiateKeys (modelPrims synX realPEParams)
      (initiateInput realPEParams synMeA synBundleB synTInit) = some (dk, hdr) := by
    set P := modelPrims synX realPEParams
    set inp := initiateInput realPEParams synMeA synBundleB synTInit
    have hs := (Bool.and_eq_true _ _).mp hsigs
    have henc : P.kemEncaps inp.bundle.pqspkB inp.kemCoins =
        some (vecU8 (realPEParams.Q.encaps synKlrPub (initiateKemCoins synTInit)).2,
              vecU8 (realPEParams.Q.encaps synKlrPub (initiateKemCoins synTInit)).1) := by
      dsimp only [P, inp, initiateInput, synBundleB, honestBundle, synKB, modelPrims,
        blockLevelPrims]
      simp only [vecU8_length, SignalPqxdh.kyberPkLen,
        beq_self_eq_true, ↓reduceIte, u8Vec_vecU8]
    have hnz : ∀ (a : List UInt8) (b : List.Vector (BitVec 8) 32),
        (P.x25519 a (vecU8 (realPEParams.C.pubKey (clampScalar b))) !=
          List.replicate 32 0) = true := by
      intro a b; refine bne_iff_ne.mpr fun h0 => ?_
      have h1 : P.x25519 a (vecU8 (realPEParams.C.pubKey (clampScalar b))) =
          vecU8 (realPEParams.C.X (clampScalar (u8Vec 32 a))
            (realPEParams.C.pubKey (clampScalar b))) := by
        dsimp only [P, modelPrims, blockLevelPrims]
        rw [u8Vec_vecU8]
      rw [h1] at h0; have hv := congrArg (u8Vec 32) h0
      rw [u8Vec_vecU8,
        show u8Vec 32 (List.replicate 32 0) = List.Vector.replicate 32 0#8 from by
          rw [← (by decide : vecU8 (List.Vector.replicate 32 (0#8 : BitVec 8)) =
            List.replicate 32 0), u8Vec_vecU8]] at hv
      exact realCrypto_x25519_ne_zero (u8Vec 32 a) b hv
    exact initiateKeys_some_of P inp rfl hs.1 hs.2 _ _ henc
      (hnz _ synSpkPriv) (hnz _ synMeB.idPriv) (hnz _ synSpkPriv) rfl
  obtain ⟨dk, hdr, hIK⟩ := hIK_ex
  set rk0 := bytesToKey32 (ofU8 dk.rootKey)
  set ck0 := bytesToKey32 (ofU8 dk.chainKey)
  set pqr0 := bytesToKey32 (ofU8 dk.pqrKey)
  set pA := rootKdf realPEParams.C.F rk0
    (realPEParams.C.X (clampScalar (keyToBytesVec32 synCoinsA))
      (realPEParams.C.pubKey (clampScalar synSpkPriv))).toList
  set idA_key : IdentityKey := ⟨(keyPairOf realPEParams.C synMeA.idPriv).publicKey⟩
  set idB_key : IdentityKey := ⟨⟨synBundleB.idPub⟩⟩
  let xA := initiatorRecordExtras synMeA synBundleB ⟨u8Vec 32 hdr.ekAPk⟩ (u8Vec 1568 hdr.kemCt)
  exact ⟨⟨xA, ⟨.A, synInitSession pA ck0 pqr0, 0, [0]⟩, pA, ck0, pqr0⟩,
    initiateState_of_eq synX realPEParams .A synMeA synBundleB synTInit dk hdr _ hIK
      (initializeInitiatorSession_honest idA_key idB_key synSpkPriv rk0 ck0 pqr0 synCoinsA),
    rfl, rfl, rfl, ⟨_, rfl, by simp [kyberKey, List.Vector.toList_length]⟩⟩

private noncomputable def synInitW : SynInitWitness := Classical.choose syn_initiateState_some
noncomputable def synXA : RecordExtras := synInitW.xA
noncomputable def synGA : GhostState Bytes := synInitW.gA
noncomputable def synPA : RootKey × CryptoGames.Ratchet.ChainKey := synInitW.pA
noncomputable def synCk0 : BitVec 256 := synInitW.ck0
noncomputable def synPqr0 : BitVec 256 := synInitW.pqr0

private theorem syn_init_spec :
    initiateState synX realPEParams .A synMeA synBundleB synTInit = some (synXA, synGA) ∧
    synGA.party = .A ∧ synGA.epoch = 0 ∧
    synGA.session = synInitSession synPA synCk0 synPqr0 ∧
    (∃ kp, synXA.kyber = some kp ∧ kp.ciphertext.length = 1569) :=
  Classical.choose_spec syn_initiateState_some

private theorem syn_init_R :
    ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B) synMeA synXA synGA :=
  reachablePqxdhSessionFor_partyAddress_iff.mpr
    (.initiate synX .A synMeA synBundleB synTInit synXA synGA syn_init_spec.1)

/-- Concrete post-`init` initiator `PqParty` shared by Bug12, Bug11, and Bug03. -/
noncomputable def synStA1 : PqParty :=
  { party := .A, me := synMeA, peerId := some ⟨⟨synBundleB.idPub⟩⟩, session := some (synXA, synGA)
    signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] }

/-- `synStA1` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem synStA1_in_domain : PqxdhPartyInSpecDomain realPEParams synStA1 := by
  have hR := reachablePqxdhSessionFor_partyAddress_iff.mp syn_init_R
  have hrec_le := reachPqFor_encodeRecord_le_1209331_of_eq syn_init_R rfl
  refine ⟨?_, ?_, List.nodup_nil, List.nodup_nil, List.nodup_nil, List.nodup_nil⟩
  · intro x g hEq
    simp only [synStA1, Option.some.injEq, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩; exact ⟨⟨synGA, hR, rfl, rfl⟩, syn_init_spec.2.1, by omega⟩
  · intro f hf
    simp only [encodeDir, synStA1, List.map_nil,
      List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    have hcap : fileCapBytes = 2097152 := rfl
    rcases hf with ((rfl | rfl | rfl) | rfl) | rfl
    · have htb := textBytes_validCliAddress
        (validCliAddress_partyAddress .A)
      have hlen : (bytesOfString (partyAddress .A).text).length ≤ 8184 := by
        rw [bytesOfString, List.length_map, String.length_toList]
        have := (validCliAddress_text_length
          (validCliAddress_partyAddress .A)).2; omega
      dsimp only; rw [htb, hcap]; exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; have hl := idKeyPair_encode_length_le_fileCapBytes realPEParams.C synMeA.idPriv
      exact ⟨by omega, fun _ => hl⟩
    · dsimp only; have hl := le32_length_le_fileCapBytes synMeA.regId
      exact ⟨by omega, fun _ => hl⟩
    · dsimp only; have hl := identityKey_serialize_length_le_fileCapBytes ⟨⟨synBundleB.idPub⟩⟩
      exact ⟨by omega, fun _ => hl⟩
    · dsimp only; rw [hcap]; exact ⟨by omega, fun _ => by omega⟩

/-- Fresh peer ratchet secret seed whose public key differs from `synBundleB.spkPub`. -/
noncomputable def synPeerKey : BitVec 256 := Classical.choose (exists_keyPair_pub_ne ⟨synBundleB.spkPub⟩)

/-- Fresh peer ratchet public key triggering `dh_ratchet_step` on `synStA1`. -/
noncomputable def synPeerRk : PublicKey := (KeyPair.generate realCrypto synPeerKey).publicKey

private theorem synPeerRk_ne_spkPub : synPeerRk ≠ ⟨synBundleB.spkPub⟩ :=
  Classical.choose_spec (exists_keyPair_pub_ne ⟨synBundleB.spkPub⟩)

/-- Fresh receive coin seed whose generated sender ratchet key differs from `synEphA.publicKey`. -/
noncomputable def synRc : BitVec 256 := Classical.choose (exists_keyPair_pub_ne synEphA.publicKey)

/-- New sender keypair generated during the clean sending DH half-step on `synRc`. -/
noncomputable def synNewSenderKp : KeyPair := KeyPair.generate realCrypto synRc

private theorem synNewSenderKp_pub_ne_ephA : synNewSenderKp.publicKey ≠ synEphA.publicKey :=
  Classical.choose_spec (exists_keyPair_pub_ne synEphA.publicKey)

/-- Receiving DH half-step output `(rk1, recvCkRaw)` shared by clean and all 3 mutants. -/
noncomputable def synDhRecvPair : RootKey × CryptoGames.Ratchet.ChainKey :=
  rootKdf realCrypto.F synPA.1
    (realCrypto.X (clampScalar (keyToBytesVec32 synCoinsA))
      (realCrypto.pubKey (clampScalar (keyToBytesVec32 synPeerKey)))).toList

/-- Sending DH half-step output `(rk2, sendCkRaw)` (clean & Bug03; omitted in Bug11). -/
noncomputable def synDhSendPair : RootKey × CryptoGames.Ratchet.ChainKey :=
  rootKdf realCrypto.F synDhRecvPair.1
    (realCrypto.X (clampScalar (keyToBytesVec32 synRc))
      (realCrypto.pubKey (clampScalar (keyToBytesVec32 synPeerKey)))).toList

/-- 1-byte plaintext (`"B"`). -/
@[expose] def synPlaintext : List (BitVec 8) := [0x42#8]

private noncomputable def synIdA : IdentityKey := ⟨(keyPairOf realPEParams.C synMeA.idPriv).publicKey⟩
private noncomputable def synIdB : IdentityKey := ⟨⟨synBundleB.idPub⟩⟩
private noncomputable def synRecvCk0 : ChainKey := ⟨synDhRecvPair.2, 0#32⟩
private noncomputable def synMkg : MessageKeyGenerator := synRecvCk0.messageKeys realCrypto.F
private noncomputable def synMks : MessageKeys :=
  synMkg.generateKeys realCrypto.F none
private noncomputable def synRecvAddrs : Option (List (BitVec 8)) :=
  serializedPartyAddresses uuidTryParse .B .A
private noncomputable def synCiphertext : List (BitVec 8) :=
  aesCbcEncrypt realCrypto.E synMks.cipherKey synMks.iv synPlaintext

/-- Concrete valid whisper `SignalMessage` for `synStA1` triggering `dh_ratchet_step` and
`spqr::recv` `Ordering::Greater` with zero ML-KEM calls. -/
noncomputable def synSm : SignalMessage :=
  SignalMessage.new realCrypto.F protoSignalCodec currentVersion synMks.macKey
    synRecvAddrs synPeerRk 0#32 0#32 synCiphertext synIdB synIdA synPqMsg

/-- Concrete whisper `recv` CLI input shared by Bug12, Bug11, and Bug03. -/
@[expose] noncomputable def synRecvInp : Inputs :=
  pqRecvInputs realPEParams synStA1 (wireWhisper :: synSm.serialized) synRc

theorem synRecvInp_argv : synRecvInp.argv = (Cmd.recv (partyAddress .B)).argv := by
  unfold synRecvInp pqRecvInputs; rfl

theorem synSm_tryFrom : SignalMessage.tryFrom protoSignalCodec synSm.serialized = .ok synSm := by
  have hshort := signalWireShort_firstMsg uuidTryParse .B .A synPeerRk realCrypto.E
    synMks.cipherKey synMks.iv synPlaintext synPqMsg (by decide) (by decide)
  exact tryFrom_new realCrypto.F currentVersion synMks.macKey synRecvAddrs synPeerRk
    0#32 0#32 synCiphertext synIdB synIdA synPqMsg (signalRoundTripShort_proto _ _ hshort)

private theorem synSm_verifyMac :
    synSm.verifyMacWithAddresses realCrypto.F synRecvAddrs synIdB synIdA synMks.macKey = true :=
  verifyMacWithAddresses_new realCrypto.F protoSignalCodec currentVersion synMks.macKey
    synRecvAddrs synRecvAddrs synPeerRk 0#32 0#32 synCiphertext synIdB synIdA synPqMsg
    (addrsOk_refl _)

private theorem synSm_aesDec :
    aesCbcDecrypt aes256Dec synMks.cipherKey synMks.iv synSm.ciphertext = some synPlaintext :=
  aesCbcDecrypt_aes256Enc synMks.cipherKey synMks.iv synPlaintext

theorem synSm_serialized_len_le : synSm.serialized.length ≤ 513 :=
  signalMessage_new_len_le (F := realCrypto.F) (ver := currentVersion)
    (macK := synMks.macKey) (addrs := synRecvAddrs) (rk := synPeerRk) (ctr := 0#32)
    (pctr := 0#32) (ptext := synPlaintext) (sIk := synIdB) (rIk := synIdA) (pqMsg := synPqMsg)
    (k := synMks.cipherKey) (iv := synMks.iv) (by decide : synPqMsg.length ≤ 64)
    (fun _ ha => by have := addrsE_length ha; omega)

theorem synRecv_stdin_within_cap : (wireWhisper :: synSm.serialized).length ≤ stdinCapBytes := by
  have hle := synSm_serialized_len_le; have hcap : stdinCapBytes = 1048576 := rfl
  simp only [List.length_cons]; omega

/-! ## 4. Shared `CliProtocolModelOps`, Mutant Evaluators, & Unified Separation -/

/-- `CliProtocolModelOps` for the 3 synthetic ratchet-state mutants: disables `SampleNTT`
excuses, keeps `verify_mac` enabled, and restricts `spqr::recv` to `synSpqrRecvGreater`. -/
@[expose] noncomputable def synProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    allowSampleNttExcuse := False
    allowSignalMsgVerifyMac := True
    spqrRecvTerminates := synSpqrRecvGreater }

/-- Closed HRM stack bound matching `cliProtocolOps` / `cliStoresSpqrOps`. -/
@[expose] noncomputable def synHrmStack : Nat := hrmStackMax synProtocolOps cliStoresSpqrOps

/-- Pure DH ratchet step of `Synthetic/Bug11` (`synthetic-dh-ratchet-no-send-step`): performs
only the receiving half-step and leaves `senderChain` and `previousCounter` unchanged. -/
@[expose] def evalDhRatchetStepBug11 (pops : CliProtocolModelOps)
    (rs : RatchetState) (theirEk : PublicKey) : Option (RatchetState × ChainKey) :=
  match rs.senderChain with
  | none => none
  | some oldSc =>
    match pops.createChainEval (keyToBytes32 rs.rootKey) theirEk oldSc.ratchetKey.privateKey with
    | .error _ => none
    | .ok (rk1Bs, recvCk) =>
      let appended := rs.receiverChains ++ [⟨theirEk, some recvCk, []⟩]
      let trimmed := appended.drop (appended.length - 5)
      some ({ rs with rootKey := bytesToKey32 rk1Bs, receiverChains := trimmed }, recvCk)

/-- Pure `try_decrypt_with_state` evaluator for `Synthetic/Bug11`. -/
@[expose] def evalTryDecryptBug11 (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage)
    (senderName : List (BitVec 8)) (senderDev : BitVec 8)
    (recipientName : List (BitVec 8)) (recipientDev : BitVec 8)
    (_tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey) :=
  let selfSession := ratchetIsSelfSend sd recipientName senderName
  match pops.trExtract sd selfSession with
  | .error _ => .err
  | .ok tr =>
    let chainStepOpt : Option (RatchetState × ChainKey) :=
      match (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with
      | none => none
      | some (some ck) => some (tr.ratchet, ck)
      | some none => evalDhRatchetStepBug11 pops tr.ratchet sm.senderRatchetKey
    match chainStepOpt with
    | none => .err
    | some (rs1, ck) =>
      let (mkRes, rs2) :=
        pops.consumeMkEval F sm.senderRatchetKey ck sm.counter .whisper rs1
      match mkRes with
      | .error .panic => .panic
      | .error _ => .err
      | .ok mkg =>
        match recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with
        | .error (.panic _) => .panic
        | .error (.err _) => .err
        | .ok spqrOut =>
          match recvKeyToSalt? spqrOut.key with
          | none => .panic
          | some salt =>
            let mks := evalMkgGenerateKeys F (.seed mkg) salt
            let serAddrs :=
              serializeProtocolAddresses uuidTryParse
                senderName (senderDev.zeroExtend 32)
                recipientName (recipientDev.zeroExtend 32)
            if !sm.verifyMacWithAddresses F serAddrs
                tr.remoteIdentityKey tr.localIdentityKey mks.macKey then
              .err
            else
              match aesCbcDecrypt aes256Dec
                  (bytesToKey (keyToBytes32 mks.cipherKey))
                  (bytesToBlock (blockToBytesLE mks.iv))
                  sm.ciphertext with
              | none => .err
              | some pt =>
                let tr' : TripleRatchet (List (BitVec 8)) :=
                  { tr with ratchet := rs2, pqrState := spqrOut.state }
                let sd'' : ProtoSessionData :=
                  { applyTrProto tr' sd with
                    pendingPreKey := none
                    pendingKyberPreKey := none }
                .ok (pt, sd'', tr.remoteIdentityKey)

/-- Sets `senderRatchetKeyPrivate := priv` on the `idx`-th element of a `ProtoChainData` list. -/
@[expose] def setNthRecvChainPriv (idx : Nat) (priv : List (BitVec 8))
    (chs : List ProtoChainData) : List ProtoChainData :=
  chs.mapIdx fun i ch => if i = idx then { ch with senderRatchetKeyPrivate := priv } else ch

/-- Pure `try_decrypt_with_state` evaluator for `Synthetic/Bug03`
(`synthetic-recv-chain-priv-retained`). -/
@[expose] def evalTryDecryptBug03 (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage)
    (senderName : List (BitVec 8)) (senderDev : BitVec 8)
    (recipientName : List (BitVec 8)) (recipientDev : BitVec 8)
    (tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey) :=
  match evalTryDecryptWithState F K pops sd sm senderName senderDev recipientName recipientDev tape with
  | .panic => .panic
  | .err => .err
  | .ok (pt, sd'', rik) =>
    let selfSession := ratchetIsSelfSend sd recipientName senderName
    match pops.trExtract sd selfSession with
    | .ok tr =>
      match (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption,
          tr.ratchet.senderChain with
      | some none, some oldSc =>
        if tr.ratchet.receiverChains.length ≤ 4 then
          let rcs' := setNthRecvChainPriv tr.ratchet.receiverChains.length
            oldSc.ratchetKey.privateKey.bytes.toList sd''.receiverChains
          .ok (pt, { sd'' with receiverChains := rcs' }, rik)
        else .ok (pt, sd'', rik)
      | _, _ => .ok (pt, sd'', rik)
    | .error _ => .ok (pt, sd'', rik)

/-- Happy-path `try_decrypt_with_state` preconditions shared by Bug12, Bug11, and Bug03. -/
@[expose] def synTryHappyDom
    (sd : ProtoSessionData) (sm : SignalMessage)
    (rName : List (BitVec 8)) (lName : List (BitVec 8)) (tape : List (BitVec 8)) : Prop :=
  (∀ tr, synProtocolOps.trExtract sd false = .ok tr →
    ¬ sd.remoteIdentityPublic.isEmpty ∧
    decodeIdentityKey sd.remoteIdentityPublic = .ok tr.remoteIdentityKey ∧
    (∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map .ofReceiverChain) ∧
    ChainsOk tr.ratchet ∧
    tr.ratchet.maxForwardJumps ≤ 25000 ∧
    (∀ rs1 ck, evalDhRatchetStep synProtocolOps tr.ratchet sm.senderRatchetKey tape =
      some (rs1, ck) → ChainsOk rs1) ∧
    (∀ rs1 ck, evalDhRatchetStepBug11 synProtocolOps tr.ratchet sm.senderRatchetKey =
      some (rs1, ck) → ChainsOk rs1) ∧
    tr.pqrState.length ≤ 300000 ∧
    synProtocolOps.trPqrValid tr.pqrState ∧
    tr.ratchet.receiverChains.length ≤ 4 ∧
    (∀ rc ∈ tr.ratchet.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61) ∧
    tr.ratchet.findReceiverChainKey sm.senderRatchetKey = .ok none ∧
    tr.ratchet.senderChain.isSome ∧
    sm.counter = 0#32 ∧
    32 ≤ tape.length ∧
    synSpqrRecvGreater tr.pqrState sm.pqRatchet) ∧
  (∃ localIk remoteIk,
    decodeIdentityKey sd.localIdentityPublic = .ok localIk ∧
    decodeIdentityKey sd.remoteIdentityPublic = .ok remoteIk ∧
    isSameAccountBool localIk lName remoteIk rName = false ∧
    ∃ tr, synProtocolOps.trExtract sd false = .ok tr)

/-- Evaluator signature for `try_decrypt_with_state` variants. -/
abbrev TryDecryptFn :=
  ProtoSessionData → SignalMessage → List (BitVec 8) → BitVec 8 →
    List (BitVec 8) → BitVec 8 → List (BitVec 8) →
    HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey)

/-- Single-path happy-path domain predicate for `libsignal_cli_ratchet::decrypt_signal`. -/
@[expose] def synDecSignalDom (evalTry : TryDecryptFn)
    (persistMut : ProtoSessionData → ProtoSessionData → ProtoSessionData)
    (entries : FsPath → Option FsEntry) (sm : SignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (_chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8)) : Prop :=
  rName.length ≤ 8180 ∧ lName.length ≤ 8180 ∧
  (serviceIdParse uuidTryParse rName).isSome ∧ (serviceIdParse uuidTryParse lName).isSome ∧
  8 ≤ sm.serialized.length ∧ sm.serialized.length < 2 ^ 58 ∧
  sm.pqRatchet.length ≤ 2097152 ∧ sm.ciphertext.length ≤ MAX_MALLOC_REQ ∧
  sm.ciphertext.length ≤ sm.serialized.length + 4096 ∧
  DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev) ∧
  DirValidRead entries identitiesDirBytes chIdPeers rName ∧
  chIdPeers.length ≤ 64 ∧ chSess.length ≤ 64 ∧
  (∀ bs, dirGetOpt entries sessionsDirBytes chSess (addressTextBytes rName rDev) = some bs →
    bs ≠ [] → cliStoresSpqrOps.sessDeserBounded bs) ∧
  ∃ sd pt sdAfter remoteIk,
    evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev = some (some ([], some sd)) ∧
    sd.sessionVersion ≠ 0#32 ∧ sd.sessionVersion = sm.messageVersion.zeroExtend 32 ∧
    sd.localIdentityPublic.length = 33 ∧ sd.remoteIdentityPublic.length = 33 ∧
    sd.rootKey.length = 32 ∧ sd.aliceBaseKey.length = 33 ∧ sd.pqRatchetState.length ≠ 0 ∧
    (∃ sc, sd.senderChain = some sc ∧
      sc.senderRatchetKey.length ≠ 0 ∧ sc.senderRatchetKeyPrivate.length ≠ 0 ∧
      (∃ ck, sc.chainKey = some ck ∧ ck.key.length ≠ 0) ∧ sc.messageKeys = []) ∧
    (∃ rc, sd.receiverChains = [rc] ∧
      rc.senderRatchetKey.length ≠ 0 ∧ rc.senderRatchetKeyPrivate = [] ∧
      (∃ ck, rc.chainKey = some ck ∧ ck.key.length ≠ 0) ∧ rc.messageKeys = []) ∧
    (∃ ppk, sd.pendingPreKey = some ppk ∧ ppk.baseKey.length ≠ 0) ∧
    (∃ pkk, sd.pendingKyberPreKey = some pkk ∧ pkk.ciphertext.length ≠ 0) ∧
    SessionStructureCloneBounded sd ∧
    amortizedSessionClonePhysCost sd ≤ 33554432 ∧
    amortizedSessionCloneSlotsCost sd ≤ 16384 ∧
    evalTry sd sm rName rDev lName lDev tape = .ok (pt, sdAfter, remoteIk) ∧
    evalPeerIdentity entries chIdPeers rName = some (some remoteIk) ∧
    cliStoresSpqrOps.sessSerBounded [] (some (persistMut sd sdAfter)) ∧
    synTryHappyDom sd sm rName lName tape

/-- Pure evaluator for `libsignal_cli_ratchet::decrypt_signal`. -/
@[expose] noncomputable def synDecSignalEval (evalTry : TryDecryptFn)
    (persistMut : ProtoSessionData → ProtoSessionData → ProtoSessionData)
    (entries : FsPath → Option FsEntry) (sm : SignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges) :=
  match evalLoadSession cliStoresSpqrOps.sessDec entries chSess rName rDev with
  | none | some none | some (some (_, none)) => .err
  | some (some (prev, some sd)) =>
    let sessVer : BitVec 32 := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
    if sessVer != sm.messageVersion.zeroExtend 32 then .err
    else
      match evalTry sd sm rName rDev lName lDev tape with
      | .panic => .panic
      | .err => .err
      | .ok (pt, sdAfter, remoteIk) =>
        match evalPeerIdentity entries chIdPeers rName with
        | none => .err
        | some peerOpt =>
          let trusted : Bool := match peerOpt with | none => true | some known => known == remoteIk
          if !trusted then .err
          else
            let chPeers' := dirUpsert chIdPeers rName remoteIk.publicKey.serialize
            match cliStoresSpqrOps.sessEnc prev (some (persistMut sd sdAfter)) with
            | none => .err
            | some serBs =>
              let chSess' := dirUpsert chSess (addressTextBytes rName rDev) serBs
              .ok (pt, chIdOwn, chPeers', chSess')

/-- Builds a `CliHrmModelOps` whose `decrypt_signal` uses `(evalTry, persistMut)`. -/
@[expose] noncomputable def mkSynHops (evalTry : TryDecryptFn)
    (persistMut : ProtoSessionData → ProtoSessionData → ProtoSessionData) : CliHrmModelOps where
  initDom := fun _ _ _ _ _ _ _ _ _ _ => False
  initEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  decPrekeyDom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
  decPrekeyEval := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .err
  encDom := fun _ _ _ _ _ _ _ _ _ _ => False
  encEval := fun _ _ _ _ _ _ _ _ _ _ => .err
  decSignalDom := synDecSignalDom evalTry persistMut
  decSignalEval := synDecSignalEval evalTry persistMut
  initPhys := handshakeInitPhys synProtocolOps cliStoresSpqrOps
  initSlots := handshakeInitSlots synProtocolOps cliStoresSpqrOps
  hrmPhys := ratchetPhys synProtocolOps cliStoresSpqrOps
  hrmSlots := ratchetSlots synProtocolOps cliStoresSpqrOps
  hrmStack := synHrmStack

/-- `CliHrmModelOps` for `Synthetic/Bug12` (`synthetic-decrypt-clone-not-persisted`). -/
@[expose] noncomputable def bug12Hops : CliHrmModelOps :=
  mkSynHops (evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synProtocolOps) (fun sd _ => sd)

/-- `CliHrmModelOps` for `Synthetic/Bug11` (`synthetic-dh-ratchet-no-send-step`). -/
@[expose] noncomputable def bug11Hops : CliHrmModelOps :=
  mkSynHops (evalTryDecryptBug11 realCrypto.F realPqxdhPrims.K synProtocolOps) (fun _ sd' => sd')

/-- `CliHrmModelOps` for `Synthetic/Bug03` (`synthetic-recv-chain-priv-retained`). -/
@[expose] noncomputable def bug03Hops : CliHrmModelOps :=
  mkSynHops (evalTryDecryptBug03 realCrypto.F realPqxdhPrims.K synProtocolOps) (fun _ sd' => sd')

/-! ## 5. Exact Clean, Bug12, Bug11, & Bug03 Post-Receive States & Separation -/

private noncomputable def synRecvCk1 : ChainKey :=
  ⟨bytesToKey32 (chainHmac realCrypto.F synDhRecvPair.2 chainKeySeed), 1#32⟩

private noncomputable def synCleanSession : SessionState Bytes :=
  { synGA.session with
    rootKey := synDhSendPair.1
    senderChain := some ⟨synNewSenderKp, ⟨synDhSendPair.2, 0#32⟩⟩
    receiverChains := [⟨⟨synBundleB.spkPub⟩, some ⟨synCk0, 0#32⟩, []⟩,
                       ⟨synPeerRk, some synRecvCk1, []⟩]
    previousCounter := 0#32, pendingPreKey := false
    pqRatchetState := synSpqrAfterState synPqr0 }

private noncomputable def synSdInit : ProtoSessionData := .ofSession (pqSessionOf synXA synGA)
private noncomputable def synSdClean : ProtoSessionData :=
  .ofSession (pqSessionOf synXA { synGA with session := synCleanSession })
private noncomputable def synSdBug11 : ProtoSessionData :=
  { synSdClean with
    rootKey := keyToBytes32 synDhRecvPair.1
    senderChain := some (.ofSenderChain ⟨synEphA, ⟨synPA.2, 0#32⟩⟩) }
private noncomputable def synSdBug03 : ProtoSessionData :=
  { synSdClean with
    receiverChains := setNthRecvChainPriv 1 synEphA.privateKey.bytes.toList
      synSdClean.receiverChains }

private theorem syn_rootCreateChain_recv :
    rootCreateChain realCrypto synPA.1 synPeerRk synEphA.privateKey =
      .ok (synDhRecvPair.1, synRecvCk0) :=
  rootCreateChain_honest realCrypto realCrypto_x25519_ne_zero synPA.1
    (keyToBytesVec32 synCoinsA)
    (keyToBytesVec32 synPeerKey)

private theorem syn_rootCreateChain_send :
    rootCreateChain realCrypto synDhRecvPair.1 synPeerRk synNewSenderKp.privateKey =
      .ok (synDhSendPair.1, ⟨synDhSendPair.2, 0#32⟩) :=
  rootCreateChain_honest realCrypto realCrypto_x25519_ne_zero synDhRecvPair.1
    (keyToBytesVec32 synRc)
    (keyToBytesVec32 synPeerKey)

private theorem syn_createChainEval_recv :
    synProtocolOps.createChainEval (keyToBytes32 synPA.1) synPeerRk synEphA.privateKey =
      .ok (keyToBytes32 synDhRecvPair.1, synRecvCk0) := by
  change cliProtocolOps.createChainEval _ _ _ = _
  rw [cliProtocolFullLawsFor_holds.createChainEval_eq, syn_rootCreateChain_recv]; rfl

private theorem list_drop_sub5_two {α : Type} (a b : α) :
    ([a] ++ [b]).drop (([a] ++ [b]).length - 5) = [a, b] := rfl

private theorem syn_sdInit_ik_facts :
    decodeIdentityKey synSdInit.localIdentityPublic = .ok synIdA ∧
    synSdInit.remoteIdentityPublic.isEmpty = false ∧
    decodeIdentityKey synSdInit.remoteIdentityPublic = .ok synIdB ∧
    isSameAccountBool synIdA (bytesOfString (partyAddress .A).name)
      synIdB (bytesOfString (partyAddress .B).name) = false ∧
    ratchetIsSelfSend synSdInit (bytesOfString (partyAddress .A).name)
      (bytesOfString (partyAddress .B).name) = false := by
  have hsess := syn_init_spec.2.2.2.1
  have hloc : decodeIdentityKey synSdInit.localIdentityPublic = .ok synIdA := by
    dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]
    exact decodeIdentityKey_serialize synIdA
  have hrem_ne : synSdInit.remoteIdentityPublic.isEmpty = false := by
    dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]; rfl
  have hrem : decodeIdentityKey synSdInit.remoteIdentityPublic = .ok synIdB := by
    dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]
    exact decodeIdentityKey_serialize synIdB
  have hsame := isSameAccountBool_validPair
    validAddressPair_partyAddress .A synIdA synIdB
  refine ⟨hloc, hrem_ne, hrem, hsame, ?_⟩
  unfold ratchetIsSelfSend; rw [hloc, hrem_ne, hrem]; exact hsame

local macro "dsimp_mut" : tactic => `(tactic|
  dsimp only [bind, Bind.bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont,
    StateT.bind, StateT.pure, StateT.map, ExceptT.pure, pure, Pure.pure,
    get, getThe, MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
    liftE, Mut.exec, ExceptT.run, StateT.run, Id.run,
    monadLift, MonadLift.monadLift, MonadLiftT.monadLift, liftM, ExceptT.lift, Functor.map,
    RatchetState.findReceiverChainKey, RatchetState.findReceiverChainIndex,
    List.findIdx?, List.findIdx?.go])

private theorem tryDecryptFromRecord_dhStep_zero
    (C : Crypto) (S : Spqr Bytes Bytes)
    (addrs : Option (List (BitVec 8))) (sm : SignalMessage) (rc : BitVec 256)
    (st : SessionState Bytes) (idA idB : IdentityKey)
    (rk0 : RootKey) (spkPub peerRk : PublicKey)
    (ck0 sck0 : BitVec 256) (ephA newKp : KeyPair) (pqr0 pqr1 : Bytes)
    (rk1 : RootKey) (recvCk0 : ChainKey)
    (rk2 : RootKey) (sendCkKey : BitVec 256)
    (recvCk1 : ChainKey) (mkg : MessageKeyGenerator)
    (mks : MessageKeys) (pt : List (BitVec 8))
    (hst : st = { sessionVersion := BitVec.ofNat 32 currentVersion.toNat
                  localIdentity := idA, remoteIdentity := some idB, rootKey := rk0
                  previousCounter := 0, senderChain := some ⟨ephA, ⟨sck0, 0#32⟩⟩
                  receiverChains := [⟨spkPub, some ⟨ck0, 0#32⟩, []⟩]
                  pendingPreKey := true, pqRatchetState := pqr0 })
    (hver : ¬ (st.version.toNat ≠ sm.messageVersion.toNat))
    (hsrk : sm.senderRatchetKey = peerRk) (hctr : sm.counter = 0#32)
    (hne : (spkPub == peerRk) = false)
    (hrec : rootCreateChain C rk0 peerRk ephA.privateKey = .ok (rk1, recvCk0))
    (hidx0 : recvCk0.index = 0#32) (hkp : KeyPair.generate C rc = newKp)
    (hsnd : rootCreateChain C rk1 peerRk newKp.privateKey = .ok (rk2, ⟨sendCkKey, 0#32⟩))
    (hnext : recvCk0.nextChainKey C.F = .ok recvCk1)
    (hspqr_pan : S.recvPanics pqr0 sm.pqRatchet = false)
    (hspqr_m : S.recv pqr0 sm.pqRatchet = .ok (pqr1, none))
    (hmkg : recvCk0.messageKeys C.F = mkg) (hmks : mkg.generateKeys C.F none = mks)
    (hmac : sm.verifyMacWithAddresses C.F addrs idB idA mks.macKey = true)
    (hcbc : aesCbcDecrypt C.D mks.cipherKey mks.iv sm.ciphertext = some pt) :
    SessionState.tryDecryptFromRecord C S addrs sm .whisper rc st =
      (.ok pt, { st with
        rootKey := rk2, senderChain := some ⟨newKp, ⟨sendCkKey, 0#32⟩⟩
        receiverChains := [⟨spkPub, some ⟨ck0, 0#32⟩, []⟩, ⟨peerRk, some recvCk1, []⟩]
        previousCounter := 0#32, pendingPreKey := false, pqRatchetState := pqr1 }) := by
  have hcnt : ¬ ((0#32 : BitVec 32) < 0#32) := by decide
  have hsub0 : ((0#32 : BitVec 32) - 0#32).toNat = 0 := by decide
  unfold SessionState.tryDecryptFromRecord; simp only [hver, ↓reduceIte]; rw [hst]
  dsimp only [SessionState.tryDecryptWithState, TripleRatchet.fromSessionState,
    SessionState.takeRatchetState, SessionState.takePqRatchetState,
    TripleRatchet.decrypt, TripleRatchet.onRatchet, zoom,
    RatchetState.ensureReceiverChain, RatchetState.dhRatchetStep, RatchetState.takeRootKey,
    RatchetState.evictReceiverChains, maxReceiverChains,
    RatchetState.consumeMessageKey, RatchetState.advanceChain, RatchetState.setReceiverChainKey]
  dsimp_mut; rw [hsrk, hctr]; simp only [hne, Bool.false_eq_true, ↓reduceIte]
  dsimp_mut; rw [hrec]; dsimp_mut; rw [hkp, hsnd]; dsimp_mut; rw [list_drop_sub5_two]
  simp only [hidx0, hcnt, hsub0, maxForwardJumps,
    Nat.not_lt_zero, ↓reduceIte]
  dsimp only [RatchetState.advanceChain]; dsimp_mut; rw [hnext]; dsimp_mut
  simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.set]; dsimp_mut
  simp only [hspqr_pan, Bool.false_eq_true, ↓reduceIte]
  rw [hspqr_m]; dsimp_mut; rw [hmkg, hmks, hmac, hcbc]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    show (if (0#32 : BitVec 32) = 0 then (0 : BitVec 32) else 0#32 - 1) = 0#32 from rfl]
  dsimp only [TripleRatchet.applyToSessionState, SessionState.clearUnacknowledgedPreKeyMessage]
  dsimp_mut

private theorem syn_clean_tryDecryptFromRecord :
    SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
        synRecvAddrs synSm .whisper synRc synGA.session =
      (.ok synPlaintext, synCleanSession) := by
  have hst := syn_init_spec.2.2.2.1
  have hspqr_ok := synSpqrRecv_greater_ok synPqr0
  exact tryDecryptFromRecord_dhStep_zero realCrypto (pqxdhSpqrSession realPEParams)
    synRecvAddrs synSm synRc synGA.session synIdA synIdB synPA.1 ⟨synBundleB.spkPub⟩
    synPeerRk synCk0 synPA.2 synEphA synNewSenderKp
    ((pqxdhSpqrSession realPEParams).init .a2b synPqr0) (synSpqrAfterState synPqr0)
    synDhRecvPair.1 synRecvCk0 synDhSendPair.1 synDhSendPair.2 synRecvCk1
    synMkg synMks synPlaintext hst (by rw [hst]; decide) rfl rfl
    (beq_false_of_ne synPeerRk_ne_spkPub.symm) syn_rootCreateChain_recv rfl rfl
    syn_rootCreateChain_send rfl
    (by change recvPanicsB
          (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F) _ synPqMsg = false
        unfold recvPanicsB; rw [hspqr_ok])
    (by change (toSpqrModel (spqrDeps realCrypto.F realPqxdhPrims.K)
          (spqrHkdfWith realCrypto.F)).recv _ synPqMsg = _
        unfold toSpqrModel; dsimp only; rw [hspqr_ok]; rfl)
    rfl rfl synSm_verifyMac synSm_aesDec

private theorem syn_clean_R :
    ∃ g0', ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      synMeA synXA g0' ∧ g0'.session = synCleanSession :=
  reachPqFor_of_tryDecrypt syn_init_R rfl rfl synSm_tryFrom (by
    rw [pqxdhSessionParamsFor_partyAddress,
      show (pqxdhSessionParams realPEParams).expectedAddrs synGA.party =
        synRecvAddrs by rw [syn_init_spec.2.1]; rfl]
    exact syn_clean_tryDecryptFromRecord)

private theorem syn_pqRecvWhisperModel_eq :
    pqRecvWhisperModel realPEParams synStA1 synSm.serialized synRc =
      some (some ({ synStA1 with
        peerId := some synIdB
        session := some (synXA, { synGA with session := synCleanSession }) }, synPlaintext)) := by
  unfold pqRecvWhisperModel pqxdhSessionDecryptModel
  rw [show synStA1.session = some (synXA, synGA) from rfl, synSm_tryFrom]; dsimp only
  rw [show (pqxdhSessionParams realPEParams).expectedAddrs synGA.party =
      synRecvAddrs by rw [syn_init_spec.2.1]; rfl,
    show realPEParams.C = realCrypto from rfl, syn_clean_tryDecryptFromRecord]; dsimp only
  rw [show synCleanSession.remoteIdentity = some synIdB by
    dsimp only [synCleanSession]; rw [syn_init_spec.2.2.2.1]; rfl]
  simp [synStA1, PqParty.trusts, synIdB]

private theorem syn_evalTryClean_eq :
    evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synProtocolOps
        synSdInit synSm (bytesOfString (partyAddress .B).name)
        (BitVec.ofNat 8 (partyAddress .B).device)
        (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
        (keyToBytes32 synRc) =
      .ok (synPlaintext, synSdClean, synIdB) := by
  obtain ⟨_, hparty, _, hsess, _⟩ := syn_init_spec
  have hbr := evalTryDecrypt_eq_tryDecryptFromRecord_for cliProtocolFullLawsFor_holds
    validAddressPair_partyAddress synXA synGA (reachPqFor_senderChainClamped syn_init_R)
    (by rw [hsess]; rfl) synSm .whisper synRc (by rw [hsess]; rfl)
  have hmod : SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParamsFor realPEParams
        (partyAddress .A) (partyAddress .B)).expectedAddrs synGA.party)
      synSm .whisper synRc synGA.session = (.ok synPlaintext, synCleanSession) := by
    rw [pqxdhSessionParamsFor_partyAddress,
      show (pqxdhSessionParams realPEParams).expectedAddrs synGA.party =
        synRecvAddrs by rw [hparty]; rfl]
    exact syn_clean_tryDecryptFromRecord
  have h1 := hbr.1; have h2 := hbr.2 rfl
  rw [hmod] at h1; rw [h1, hparty] at h2
  dsimp only [addrOfParty, Party.other] at h2
  unfold evalTryDecryptWithState at h2 ⊢
  dsimp only [synSdInit, synProtocolOps] at h2 ⊢; exact h2

private theorem syn_trInit_eq :
    let tr0 : TripleRatchet Bytes :=
      ⟨⟨synPA.1, some ⟨synEphA, ⟨synPA.2, 0#32⟩⟩,
        [⟨⟨synBundleB.spkPub⟩, some ⟨synCk0, 0#32⟩, []⟩], 0#32, 25000⟩,
       (pqxdhSpqrSession realPEParams).init .a2b synPqr0, synIdA, synIdB⟩
    synProtocolOps.trExtract synSdInit false = .ok tr0 := by
  change cliProtocolOps.trExtract (ProtoSessionData.ofSession (pqSessionOf synXA synGA)) false = _
  rw [cliProtocolFullLawsFor_holds.trExtract_false synXA synGA
    (reachPqFor_senderChainClamped syn_init_R), syn_init_spec.2.2.2.1]; rfl

private theorem evalTryDecryptBug11_dhStep_zero
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (sd : ProtoSessionData) (sm : SignalMessage)
    (sName : List (BitVec 8)) (sDev : BitVec 8)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (tape : List (BitVec 8))
    (idA idB : IdentityKey) (rk0 : RootKey) (spkPub peerRk : PublicKey)
    (ck0 sck0 : BitVec 256) (ephA : KeyPair) (pqr0 pqr1 : Bytes)
    (rk1 : RootKey) (recvCk0 recvCk1 : ChainKey)
    (mkg : MessageKeyGenerator) (mks : MessageKeys)
    (addrs : Option (List (BitVec 8))) (pt : List (BitVec 8))
    (hself : ratchetIsSelfSend sd rName sName = false)
    (htr : pops.trExtract sd false =
      .ok ⟨⟨rk0, some ⟨ephA, ⟨sck0, 0#32⟩⟩, [⟨spkPub, some ⟨ck0, 0#32⟩, []⟩], 0#32, 25000⟩,
           pqr0, idA, idB⟩)
    (hcons : pops.consumeMkEval = fun F rk ck ctr mt rs =>
      Mut.exec (RatchetState.consumeMessageKey F rk ck ctr mt) rs)
    (hsrk : sm.senderRatchetKey = peerRk) (hctr : sm.counter = 0#32)
    (hne : (spkPub == peerRk) = false)
    (hrec : pops.createChainEval (keyToBytes32 rk0) peerRk ephA.privateKey =
      .ok (keyToBytes32 rk1, recvCk0))
    (hidx0 : recvCk0.index = 0#32) (hnext : recvCk0.nextChainKey F = .ok recvCk1)
    (hspqr : recv (spqrDeps F K) (spqrHkdfWith F) pqr0 sm.pqRatchet = .ok ⟨pqr1, some []⟩)
    (hmkg : recvCk0.messageKeys F = mkg)
    (hmks : evalMkgGenerateKeys F (.seed mkg) none = mks)
    (haddrs : serializeProtocolAddresses uuidTryParse sName (sDev.zeroExtend 32)
      rName (rDev.zeroExtend 32) = addrs)
    (hmac : sm.verifyMacWithAddresses F addrs idB idA mks.macKey = true)
    (hcbc : aesCbcDecrypt aes256Dec mks.cipherKey mks.iv sm.ciphertext = some pt) :
    evalTryDecryptBug11 F K pops sd sm sName sDev rName rDev tape =
      .ok (pt,
        { applyTrProto
            ⟨⟨rk1, some ⟨ephA, ⟨sck0, 0#32⟩⟩,
              [⟨spkPub, some ⟨ck0, 0#32⟩, []⟩, ⟨peerRk, some recvCk1, []⟩], 0#32, 25000⟩,
             pqr1, idA, idB⟩ sd with
          pendingPreKey := none, pendingKyberPreKey := none }, idB) := by
  have hcnt : ¬ ((0#32 : BitVec 32) < 0#32) := by decide
  have hsub0 : ((0#32 : BitVec 32) - 0#32).toNat = 0 := by decide
  have hkb := bytesToKey32_keyToBytes32 rk1
  unfold evalTryDecryptBug11; rw [hcons]; dsimp only; rw [hself, htr]
  dsimp only [RatchetState.findReceiverChainKey, RatchetState.findReceiverChainIndex,
    List.findIdx?, List.findIdx?.go, evalDhRatchetStepBug11]
  simp only [hsrk, hne, Bool.false_eq_true, ↓reduceIte, Except.toOption]
  rw [hrec]; dsimp only; rw [list_drop_sub5_two]
  dsimp only [RatchetState.consumeMessageKey, RatchetState.advanceChain,
    RatchetState.setReceiverChainKey]; dsimp_mut
  simp only [hctr, hidx0, hcnt, hsub0, Nat.not_lt_zero, ↓reduceIte]
  dsimp only [RatchetState.advanceChain]; dsimp_mut; rw [hnext]; dsimp_mut
  simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.set]; dsimp_mut
  simp only [hspqr, show recvKeyToSalt? (some []) = some none from rfl,
    hmkg, hmks, haddrs, hmac, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bytesToKey_keyToBytes32, bytesToBlock_blockToBytesLE, hcbc, hkb]

private theorem syn_evalTryBug11_eq :
    evalTryDecryptBug11 realCrypto.F realPqxdhPrims.K synProtocolOps
        synSdInit synSm (bytesOfString (partyAddress .B).name)
        (BitVec.ofNat 8 (partyAddress .B).device)
        (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
        (keyToBytes32 synRc) =
      .ok (synPlaintext, synSdBug11, synIdB) := by
  have haddrs : serializeProtocolAddresses uuidTryParse
      (bytesOfString (partyAddress .B).name)
      ((BitVec.ofNat 8 (partyAddress .B).device).zeroExtend 32)
      (bytesOfString (partyAddress .A).name)
      ((BitVec.ofNat 8 (partyAddress .A).device).zeroExtend 32) = synRecvAddrs := by
    have h1 := serializeAddrs_expected_for realPEParams (partyAddress .A) (partyAddress .B)
      validAddressPair_partyAddress .A
    rwa [pqxdhSessionParamsFor_partyAddress] at h1
  have h := evalTryDecryptBug11_dhStep_zero realCrypto.F realPqxdhPrims.K synProtocolOps
    synSdInit synSm (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
    (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
    (keyToBytes32 synRc) synIdA synIdB synPA.1 ⟨synBundleB.spkPub⟩ synPeerRk synCk0 synPA.2
    synEphA _ (synSpqrAfterState synPqr0) synDhRecvPair.1 synRecvCk0 synRecvCk1 synMkg synMks
    synRecvAddrs synPlaintext syn_sdInit_ik_facts.2.2.2.2 syn_trInit_eq rfl rfl rfl
    (beq_false_of_ne synPeerRk_ne_spkPub.symm) syn_createChainEval_recv rfl rfl
    (synSpqrRecv_greater_ok synPqr0) rfl rfl haddrs synSm_verifyMac synSm_aesDec
  have hsd_eq : { applyTrProto
        ⟨⟨synDhRecvPair.1, some ⟨synEphA, ⟨synPA.2, 0#32⟩⟩,
          [⟨⟨synBundleB.spkPub⟩, some ⟨synCk0, 0#32⟩, []⟩, ⟨synPeerRk, some synRecvCk1, []⟩],
          0#32, 25000⟩, synSpqrAfterState synPqr0, synIdA, synIdB⟩ synSdInit with
        pendingPreKey := none, pendingKyberPreKey := none } = synSdBug11 := by
    dsimp only [synSdBug11, synSdClean, synSdInit, applyTrProto, ProtoSessionData.ofSession,
      pqSessionOf, synCleanSession]
    rw [syn_init_spec.2.2.2.1]; rfl
  rwa [hsd_eq] at h

private theorem syn_evalTryBug03_eq :
    evalTryDecryptBug03 realCrypto.F realPqxdhPrims.K synProtocolOps
        synSdInit synSm (bytesOfString (partyAddress .B).name)
        (BitVec.ofNat 8 (partyAddress .B).device)
        (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
        (keyToBytes32 synRc) =
      .ok (synPlaintext, synSdBug03, synIdB) := by
  unfold evalTryDecryptBug03; dsimp only
  rw [syn_evalTryClean_eq, syn_sdInit_ik_facts.2.2.2.2, syn_trInit_eq]
  dsimp only [RatchetState.findReceiverChainKey, RatchetState.findReceiverChainIndex,
    List.findIdx?, List.findIdx?.go]
  simp only [show synSm.senderRatchetKey = synPeerRk from rfl,
    beq_false_of_ne synPeerRk_ne_spkPub.symm, Bool.false_eq_true, ↓reduceIte,
    Except.toOption, List.length_singleton, show (1 : Nat) ≤ 4 from by decide]; rfl

private theorem sessionDataDeserBounded_of_bounded {sd : ProtoSessionData}
    (hBnd : SessionDataBounded sd) : SessionDataDeserBounded sd := by
  rcases hBnd with ⟨_, _, _, hpq, hl1, hl2, hl3, hl4, hrc5, hrcs, hsc, hpp, hpk⟩
  refine ⟨hl1, hl2, hl3, hl4, Nat.le_trans hpq (by decide), hpp, hpk,
    Nat.le_trans hrc5 (by decide), ?_⟩
  rintro ch (hch | hch)
  · obtain ⟨c1, c2, c3, c4, c5⟩ := hrcs ch hch
    exact ⟨c1, c2, c3, c4, fun mk hmk => by
      obtain ⟨m1, m2, m3, m4⟩ := c5 mk hmk; exact ⟨by simp [m1], by simp [m2], by simp [m3], m4⟩⟩
  · obtain ⟨c1, c2, c3, c4⟩ := hsc ch hch
    exact ⟨c1, c2, c3, by simp [c4], by simp [c4]⟩

private theorem sd_bounds_of_reachPq {g0 g : GhostState Bytes}
    (hR : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      synMeA synXA g0) (hsess : g0.session = g.session) :
    let sd : ProtoSessionData := .ofSession (pqSessionOf synXA g)
    SessionDataBounded sd ∧ SessionDataDeserBounded sd ∧
      (encodeRecordStructure [] (some sd)).length ≤ 1209331 ∧
      encodeRecordStructure [] (some sd) = encodeRecordUnderExtras (fun _ => synXA) g := by
  have hBnd := sessionDataBounded_of_parts (sessionDataParts_reachPqFor hR hsess)
  have hEncEq : encodeRecordStructure [] (some (.ofSession (pqSessionOf synXA g))) =
      encodeRecordUnderExtras (fun _ => synXA) g := by
    have h := cliProtocolFullLawsFor_holds.sessEnc_curr hR hsess
    dsimp only [cliStoresSpqrOps, concreteStoresSpqrOps,
      sessEnc] at h
    exact Option.some.inj h
  exact ⟨hBnd, sessionDataDeserBounded_of_bounded hBnd,
    by rw [hEncEq]; exact reachPqFor_encodeRecord_le_1209331_of_eq hR hsess, hEncEq⟩

private theorem syn_sdInit_bounds :
    SessionDataBounded synSdInit ∧ SessionDataDeserBounded synSdInit ∧
      (encodeRecordStructure [] (some synSdInit)).length ≤ FILE_CAP := by
  obtain ⟨h1, h2, h3, _⟩ := sd_bounds_of_reachPq syn_init_R rfl
  exact ⟨h1, h2, Nat.le_trans h3 (by decide)⟩

private theorem syn_sdClean_info :
    SessionDataBounded synSdClean ∧ SessionDataDeserBounded synSdClean ∧
      (encodeRecordStructure [] (some synSdClean)).length ≤ 1209331 ∧
      encodeRecordStructure [] (some synSdClean) =
        encodeRecordUnderExtras (fun _ => synXA) { synGA with session := synCleanSession } := by
  obtain ⟨g0', hR', hs'⟩ := syn_clean_R; exact sd_bounds_of_reachPq hR' hs'

private theorem syn_sdBug11_bounds :
    SessionDataBounded synSdBug11 ∧ SessionDataDeserBounded synSdBug11 ∧
      (encodeRecordStructure [] (some synSdBug11)).length ≤ FILE_CAP := by
  obtain ⟨g0', hR', hs'⟩ := syn_clean_R
  have hp11 : SessionDataParts synSdBug11 := by
    rcases sessionDataParts_reachPqFor (g := { synGA with session := synCleanSession }) hR' hs' with
      ⟨h1, h2, _, h4, h5, _, h7, h8, h9⟩
    refine ⟨h1, h2, by simp [synSdBug11, keyToBytes32], h4, h5, fun sc hsc => ?_, h7, h8, h9⟩
    dsimp only [synSdBug11] at hsc; injection hsc with hsc'; subst hsc'
    exact ⟨Or.inr (by simp [ProtoChainData.ofSenderChain, PublicKey.serialize]),
      Or.inr (by simp [ProtoChainData.ofSenderChain]),
      fun ck hck => by injection hck with h'; subst h'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32],
      rfl⟩
  have hBnd := sessionDataBounded_of_parts hp11
  have hlen_ss : sessionStructureEncodedLen synSdBug11 = sessionStructureEncodedLen synSdClean := by
    have hsc_eq : optChainFieldLen synSdBug11.senderChain = optChainFieldLen synSdClean.senderChain := by
      simp [synSdBug11, synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession,
        optChainFieldLen, protoChainEncodedLen, optChainKeyFieldLen, protoChainKeyEncodedLen,
        ProtoChainData.ofSenderChain, PublicKey.serialize, ProtoChainKeyData.ofChainKey,
        keyToBytes32]
    have hrk_eq : synSdBug11.rootKey.length = synSdClean.rootKey.length := by
      simp [synSdBug11, synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession,
        keyToBytes32]
    unfold sessionStructureEncodedLen; dsimp only [synSdBug11] at hrk_eq hsc_eq ⊢
    rw [hrk_eq, hsc_eq]
  have hlen_eq : (encodeRecordStructure [] (some synSdBug11)).length =
      (encodeRecordStructure [] (some synSdClean)).length := by
    simp only [encodeRecordStructure_length,
      currSessionFieldLen, hlen_ss]
  exact ⟨hBnd, sessionDataDeserBounded_of_bounded hBnd,
    by rw [hlen_eq]; exact Nat.le_trans syn_sdClean_info.2.2.1 (by decide)⟩

open LibsignalBinary.Proofs.Cli.RatchetDefs in
private theorem syn_sdBug03_bounds :
    SessionDataBounded synSdBug03 ∧ SessionDataDeserBounded synSdBug03 ∧
      (encodeRecordStructure [] (some synSdBug03)).length ≤ FILE_CAP := by
  obtain ⟨g0', hR', hs'⟩ := syn_clean_R
  have hp : SessionDataParts synSdClean :=
    sessionDataParts_reachPqFor (g := { synGA with session := synCleanSession }) hR' hs'
  rcases syn_sdClean_info.1 with ⟨⟨c1, c2, c3, c4, _, _, c7, c8, c9, c10⟩,
    _, _, b4, b5, b6, b7, b8, _, _, b11, b12, b13⟩
  have hpp_none : synSdBug03.pendingPreKey = none := by
    simp [synSdBug03, synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession]
  have hpk_none : synSdBug03.pendingKyberPreKey = none := by
    simp [synSdBug03, synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession]
  have hm32 : mallocPhysCost 32 = 132608 := by decide
  have hm33 : mallocPhysCost 33 = 132656 := by decide
  have hv_p (bs : List (BitVec 8)) {n : Nat} (hl : bs.length ≤ n) :
      vecU8ClonePhysCost bs ≤ 1081344 + n := by
    unfold vecU8ClonePhysCost; have := mallocPhysCost_le_linear bs.length; split <;> omega
  have hv_s (bs : List (BitVec 8)) : vecU8CloneSlotsCost bs ≤ 64 := by
    unfold vecU8CloneSlotsCost; have := mallocSlotsCost_le_const bs.length; split <;> omega
  have hrc_eq : synSdBug03.receiverChains =
      [ProtoChainData.ofReceiverChain ⟨⟨synBundleB.spkPub⟩, some ⟨synCk0, 0#32⟩, []⟩,
       { ProtoChainData.ofReceiverChain ⟨synPeerRk, some synRecvCk1, []⟩ with
         senderRatchetKeyPrivate := synEphA.privateKey.bytes.toList }] := rfl
  have hlen_rk : ∀ pk : PublicKey, pk.serialize.length = 33 := fun _ => by simp [PublicKey.serialize]
  have hlen_ck : ∀ k : BitVec 256, (keyToBytes32 k).length = 32 := fun _ => by simp [keyToBytes32]
  have hrc_mem : ∀ ch ∈ synSdBug03.receiverChains,
      ch.senderRatchetKey.length = 33 ∧ ch.senderRatchetKeyPrivate.length ≤ 32 ∧
      (∀ ck, ch.chainKey = some ck → ck.key.length = 32) ∧ ch.messageKeys = [] := by
    intro ch hch; rw [hrc_eq] at hch
    rcases List.mem_cons.mp hch with rfl | hch2
    · exact ⟨hlen_rk _, by simp [ProtoChainData.ofReceiverChain],
        fun _ h => by injection h with h'; subst h'; exact hlen_ck _, rfl⟩
    · rw [List.mem_singleton] at hch2; subst hch2
      exact ⟨hlen_rk _, by simp [List.Vector.toList_length],
        fun _ h => by injection h with h'; subst h'; exact hlen_ck _, rfl⟩
  have hclone : SessionStructureCloneBounded synSdBug03 :=
    ⟨c1, c2, c3, c4, by rw [hrc_eq]; decide, fun ch hch => by
      obtain ⟨h1, h2, h3, h4⟩ := hrc_mem ch hch
      refine ⟨by unfold MAX_MALLOC_REQ; omega, by unfold MAX_MALLOC_REQ; omega, ?_,
        by simp [h4], by simp [h4]⟩
      cases hck : ch.chainKey with
      | none => trivial
      | some ck => have := h3 ck hck; unfold MAX_MALLOC_REQ; omega, c7, c8, c9, c10⟩
  have hphys : amortizedSessionClonePhysCost synSdBug03 ≤ 33554432 := by
    have hsc_p : amortizedOptChainClonePhys synSdBug03.senderChain = 397872 := by
      simp [synSdBug03, synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession,
        amortizedOptChainClonePhys, amortizedProtoChainClonePhys, optChainKeyClonePhysCost,
        vecU8ClonePhysCost, amortizedVecMkClonePhys, ProtoChainData.ofSenderChain,
        ProtoChainKeyData.ofChainKey, hlen_rk, hlen_ck, hm32, hm33]
    have hrc_p : amortizedVecChainClonePhys synSdBug03.receiverChains ≤ 2000000 := by
      rw [hrc_eq]; have hm208 := mallocPhysCost_le_linear 208
      simp [amortizedVecChainClonePhys, amortizedChainSliceClonePhys, amortizedProtoChainClonePhys,
        optChainKeyClonePhysCost, vecU8ClonePhysCost, amortizedVecMkClonePhys,
        ProtoChainData.ofReceiverChain, ProtoChainKeyData.ofChainKey, hlen_rk, hlen_ck, hm32, hm33]
      omega
    have hsum {a b c d e f g : Nat} : a ≤ 1081377 → b ≤ 1081377 → c ≤ 1081376 →
        d = 397872 → e ≤ 2000000 → f ≤ 1081377 → g ≤ 1367540 →
        a + b + c + d + e + 0 + 0 + f + g ≤ 33554432 := by omega
    unfold amortizedSessionClonePhysCost
    rw [hpp_none, hpk_none]
    dsimp only [optPendingPreKeyClonePhysCost, optPendingKyberClonePhysCost]
    exact hsum (hv_p _ (by change synSdClean.localIdentityPublic.length ≤ 33; rw [hp.1]))
      (hv_p _ (by change synSdClean.remoteIdentityPublic.length ≤ 33; rw [hp.2.1]))
      (hv_p _ (by change synSdClean.rootKey.length ≤ 32; rw [hp.2.2.1]))
      hsc_p hrc_p (hv_p _ (by change synSdClean.aliceBaseKey.length ≤ 33; rw [hp.2.2.2.1]))
      (hv_p _ hp.2.2.2.2.1)
  have hslots : amortizedSessionCloneSlotsCost synSdBug03 ≤ 16384 := by
    have hch_s : ∀ ch : ProtoChainData, ch.messageKeys = [] →
        amortizedProtoChainCloneSlots ch ≤ 192 := fun ch hm => by
      unfold amortizedProtoChainCloneSlots amortizedVecMkCloneSlots
      simp only [hm, List.length_nil, ↓reduceIte]
      have s1 := hv_s ch.senderRatchetKey; have s2 := hv_s ch.senderRatchetKeyPrivate
      have s3 : optChainKeyCloneSlotsCost ch.chainKey ≤ 64 := by
        cases ch.chainKey with
        | none => simp [optChainKeyCloneSlotsCost]
        | some ck => exact hv_s ck.key
      omega
    have hs_sc : amortizedOptChainCloneSlots synSdBug03.senderChain ≤ 192 := by
      unfold amortizedOptChainCloneSlots
      dsimp only [synSdBug03, synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession]
      exact hch_s _ rfl
    have hs_rc : amortizedVecChainCloneSlots synSdBug03.receiverChains ≤ 448 := by
      rw [hrc_eq]; have := mallocSlotsCost_le_const 208
      have h1 := hch_s (ProtoChainData.ofReceiverChain ⟨⟨synBundleB.spkPub⟩, some ⟨synCk0, 0#32⟩, []⟩) rfl
      have h2 := hch_s { ProtoChainData.ofReceiverChain ⟨synPeerRk, some synRecvCk1, []⟩ with
        senderRatchetKeyPrivate := synEphA.privateKey.bytes.toList } rfl
      dsimp only at h2
      simp only [amortizedVecChainCloneSlots, amortizedChainSliceCloneSlots,
        List.length_cons, List.length_nil, show 104 * (0 + 1 + 1) = 208 from rfl]
      split <;> omega
    have hsum {a b c d e f g : Nat} : a ≤ 64 → b ≤ 64 → c ≤ 64 → d ≤ 192 → e ≤ 448 →
        f ≤ 64 → g ≤ 64 → a + b + c + d + e + 0 + 0 + f + g ≤ 16384 := by omega
    unfold amortizedSessionCloneSlotsCost; rw [hpp_none, hpk_none]
    dsimp only [optPendingPreKeyCloneSlotsCost, optPendingKyberCloneSlotsCost]
    exact hsum (hv_s _) (hv_s _) (hv_s _) hs_sc hs_rc (hv_s _) (hv_s _)
  have hBnd : SessionDataBounded synSdBug03 :=
    ⟨hclone, hphys, hslots, b4, b5, b6, b7, b8, by rw [hrc_eq]; decide, fun ch hch => by
      obtain ⟨h1, h2, h3, h4⟩ := hrc_mem ch hch
      exact ⟨by omega, by omega, fun ck hck => by have := h3 ck hck; omega,
        by simp [h4], by simp [h4]⟩, b11, b12, b13⟩
  have hEncLe : (encodeRecordStructure [] (some synSdBug03)).length ≤ FILE_CAP := by
    have hcl_len := syn_sdClean_info.2.2.1
    simp only [encodeRecordStructure_length, currSessionFieldLen, prevBodySum,
      List.length_nil, Nat.zero_add, nestedMsgFieldLen] at hcl_len ⊢
    have hrc_len : protoChainListEncodedLen synSdBug03.receiverChains ≤ 200 := by
      rw [hrc_eq]
      simp only [protoChainListEncodedLen, protoChainEncodedLen, optChainKeyFieldLen,
        protoChainKeyEncodedLen, ProtoChainData.ofReceiverChain, hlen_rk,
        List.Vector.toList_length]; decide
    have hss_diff : sessionStructureEncodedLen synSdBug03 ≤
        sessionStructureEncodedLen synSdClean + 200 := by
      unfold sessionStructureEncodedLen; dsimp only [synSdBug03] at hrc_len ⊢; omega
    have := (varintLen_bounds (BitVec.ofNat 64 (sessionStructureEncodedLen synSdBug03))).2
    unfold FILE_CAP; omega
  exact ⟨hBnd, sessionDataDeserBounded_of_bounded hBnd, hEncLe⟩

private theorem syn_commit_session_at_peer (serBs : List (BitVec 8))
    (hser_len : serBs.length ≤ FS_SAFE_MAX_FILESIZE) :
    let pi := cliProcessInputs synRecvInp
    let peerAddr := partyAddress .B
    let stStores : StoresState :=
      { identityOwn := [], signed := [], kyberOneTime := [], kyberLastResort := [],
        oneTime := [], pubDir := [],
        identityPeers := [(bytesOfString peerAddr.name, synIdB.publicKey.serialize)],
        sessions := [(addressTextBytes (bytesOfString peerAddr.name)
          (BitVec.ofNat 8 peerAddr.device), serBs)] }
    CommitStoresValid (initFsState pi).entries stStores ∧
    fsView { initFsState pi with entries := commitStoresEntries (initFsState pi).entries stStores }
      (sessionFile peerAddr) = some serBs := by
  intro pi peerAddr stStores
  have hpair := validAddressPair_partyAddress
  have hpeer : ValidCliAddress peerAddr := validCliAddress_of_pair hpair .B
  have hpi_eq : pi = cliProcessInputs (pqInputsFor realPEParams (partyAddress .A)
      (partyAddress .B) synStA1 (Cmd.recv peerAddr) [] (keyToBytes32 synRc)
      (wireWhisper :: synSm.serialized)) := by
    dsimp only [pi, synRecvInp, peerAddr]; rw [← pqRecvInputsFor_partyAddress]; rfl
  have hflat : FlatTwoTierFiles pi.files := by
    rw [hpi_eq]
    exact flatTwoTierFiles_pqInputsFor realPEParams hpair synStA1 (Cmd.recv peerAddr)
      (by intro _ h; cases h) (keyToBytes32 synRc) (wireWhisper :: synSm.serialized)
  have hbnd : StoresCommitBounded stStores :=
    ⟨rfl, rfl, rfl, by unfold totalStoresEntries; simp [stStores],
     fun kv hkv => by
       rw [List.mem_singleton] at hkv; subst hkv
       exact ⟨validStoreKey_validCliName hpeer,
         by unfold PublicKey.serialize FS_SAFE_MAX_FILESIZE; simp⟩,
     nofun, nofun, nofun,
     fun kv hkv => by
       rw [List.mem_singleton] at hkv; subst hkv
       exact ⟨validStoreKey_validCliAddr hpeer, hser_len⟩⟩
  have hdirs : pi.dirs = partyDirs ++ [] := by
    rw [hpi_eq, List.append_nil]; rfl
  obtain ⟨hcv, hflat_ch, hfs⟩ := commitStoresValid_and_fsView hdirs nofun hflat hbnd
  refine ⟨hcv, ?_⟩
  rw [hfs, filesOf_eq_of_flat (flatTwoTierFiles_append hflat hflat_ch) (sessionFile peerAddr)]
  have hp_se := (normalizePath_encodeDirFor_paths hpeer 0#32).2.2.2.2.2.1
  have hn_se : Arm64.normalizePath (AtomSep.cStringOfBytes
      (LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes
        LibsignalBinary.Proofs.Cli.StoresDefs.sessionsDirBytes
        (addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)))) =
      ["sessions", peerAddr.text] := by
    rw [addressTextBytes_validCliAddress hpeer, cStringOfBytes_pathBytes,
        cStringOfBytes_static.2.2.2.2.2.1, cStringOfBytes_validCliAddress hpeer]
    exact normalizePath_pair validComp_storeDirs.2.1 (validComp_validCliAddressText_mb hpeer)
  have hns : ["sessions", peerAddr.text] ∉
      stdioPaths.map Arm64.normalizePath := fun hm =>
    (by decide : ∀ q ∈ stdioPaths.map Arm64.normalizePath,
      q.head? ≠ some "sessions") _ hm rfl
  have hfq : isFileQueryPathB ["sessions", peerAddr.text] = true :=
    (isFileQueryPathB_iff _).mpr
      ⟨by simp, fun _ _ he => by simp at he, fun _ he => by injection he with h1 _; revert h1; decide⟩
  rw [hp_se]; simp only [hns, ↓reduceIte, hfq, revLookup_append]
  unfold storesChangesToFiles; dsimp only [stStores]
  have hsess_ne : LibsignalBinary.Proofs.Cli.StoresDefs.sessionsDirBytes ≠ [] := by decide
  simp [dirChangesToFiles, LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath,
    hsess_ne, revLookup, hn_se]

private theorem syn_clean_outcome_session_file :
    let stClean : PqParty :=
      { synStA1 with
        peerId := some synIdB
        session := some (synXA, { synGA with session := synCleanSession }) }
    filesOf (synRecvInp.files ++
        encodeDir realPEParams stClean)
      (sessionFile (partyAddress .B)) =
      some (encodeRecordStructure [] (some synSdClean)) := by
  have hEncEq := syn_sdClean_info.2.2.2
  have hser_fs : (encodeRecordStructure [] (some synSdClean)).length ≤ FS_SAFE_MAX_FILESIZE :=
    Nat.le_trans syn_sdClean_info.2.2.1 (by decide)
  have hfs_eq := (commit_peer_session_fsView_for
    (W := realPEParams) (aA := partyAddress .A) (aB := partyAddress .B)
    (st := synStA1) (cmd := Cmd.recv (partyAddress .B)) (extra := [])
    (coins := keyToBytes32 synRc) (stdin := wireWhisper :: synSm.serialized)
    validAddressPair_partyAddress nofun (by intro _ h; cases h) synIdB synXA
    { synGA with session := synCleanSession } (hEncEq ▸ hser_fs)).2
  have hfs_se := (syn_commit_session_at_peer (encodeRecordStructure [] (some synSdClean)) hser_fs).2
  have hAt := congrFun hfs_eq (sessionFile (partyAddress .B))
  have hinp : pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) synStA1
      (Cmd.recv (partyAddress .B)) [] (keyToBytes32 synRc) (wireWhisper :: synSm.serialized) =
      synRecvInp := pqRecvInputsFor_partyAddress ..
  have hpa : addrOfParty (partyAddress .A) (partyAddress .B) synStA1.party.other =
      partyAddress .B := rfl
  rw [hinp, hpa, ← hEncEq] at hAt
  exact hAt.symm.trans hfs_se

private theorem chainsOk_evalDhRatchetStepBug11_of
    (pops : CliProtocolModelOps) (rs rs1 : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (h1 : ChainsOk rs) (hstep : evalDhRatchetStepBug11 pops rs theirEk = some (rs1, ck)) :
    ChainsOk rs1 := by
  unfold evalDhRatchetStepBug11 at hstep
  cases hsc : rs.senderChain <;> simp only [hsc] at hstep
  · cases hstep
  · rename_i oldSc
    cases hrec : pops.createChainEval (keyToBytes32 rs.rootKey) theirEk oldSc.ratchetKey.privateKey <;>
      simp only [hrec] at hstep
    · cases hstep
    · injection hstep with hp; rcases Prod.mk.inj hp with ⟨rfl, _⟩
      intro rc hrc
      rcases List.mem_append.mp (List.mem_of_mem_drop hrc) with hm | hm
      · exact h1 rc hm
      · rw [List.mem_singleton] at hm; subst hm; exact ⟨Nat.zero_le _, nofun⟩

private theorem syn_tryHappyDom :
    synTryHappyDom synSdInit synSm
      (bytesOfString (partyAddress .B).name)
      (bytesOfString (partyAddress .A).name)
      (keyToBytes32 synRc) := by
  obtain ⟨hloc_dec, hrem_ne, hrem_dec, hself_f, _⟩ := syn_sdInit_ik_facts
  refine ⟨fun tr htr => ?_, synIdA, synIdB, hloc_dec, hrem_dec, hself_f, _, syn_trInit_eq⟩
  rw [syn_trInit_eq] at htr; injection htr with htr'; subst htr'
  have ht0 := topStateTight_init realCrypto.F realPqxdhPrims.K .a2b synPqr0
  have hch0 : ChainsOk
      ⟨synPA.1, some ⟨synEphA, ⟨synPA.2, 0#32⟩⟩,
       [⟨⟨synBundleB.spkPub⟩, some ⟨synCk0, 0#32⟩, []⟩], 0#32, 25000⟩ := by
    intro rc hrc; rw [List.mem_singleton] at hrc; subst hrc; exact ⟨Nat.zero_le _, nofun⟩
  refine ⟨by simp [hrem_ne], hrem_dec,
    ⟨[⟨⟨synBundleB.spkPub⟩, some ⟨synCk0, 0#32⟩, []⟩], by
      dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]
      rw [syn_init_spec.2.2.2.1]; rfl⟩,
    hch0, Nat.le_refl _,
    fun _ _ hstep => (chainsOk_of_ratEvalDhRatchetStep hch0 hstep).2,
    fun rs1 ck hstep => chainsOk_evalDhRatchetStepBug11_of synProtocolOps _ rs1 _ ck hch0 hstep,
    Nat.le_trans (topStateTight_length_le _ _ ht0) (by decide), ht0, by decide,
    (fun rc hrc g hg => by rw [List.mem_singleton] at hrc; subst hrc; cases hg),
    (by dsimp only [RatchetState.findReceiverChainKey, RatchetState.findReceiverChainIndex,
          List.findIdx?, List.findIdx?.go]
        simp only [show synSm.senderRatchetKey = synPeerRk from rfl,
          beq_false_of_ne synPeerRk_ne_spkPub.symm, Bool.false_eq_true, ↓reduceIte]),
    rfl, rfl, (by simp [keyToBytes32]), ⟨synPqr0, rfl, rfl⟩⟩

/-- Witness statement asserting `hops` executes `synRecvInp` and disagrees with the clean model. -/
abbrev SynRecvRefutes (hops : CliHrmModelOps) : Prop :=
  let fs0 := initFsState (cliProcessInputs synRecvInp)
  let cmd := Cmd.recv (partyAddress .B)
  cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries
    (keyToBytes32 synRc) (wireWhisper :: synSm.serialized) ∧
  cliExecEval (cliRunEval hops) cmd fs0 (keyToBytes32 synRc) (wireWhisper :: synSm.serialized) ≠
    pqxdhExpectedOutcome realPEParams synRecvInp
      (pqRecvWhisperModel realPEParams synStA1 synSm.serialized synRc)

private theorem syn_recv_exec_and_ne (evalTry : TryDecryptFn)
    (persistMut : ProtoSessionData → ProtoSessionData → ProtoSessionData)
    (sdAfter : ProtoSessionData)
    (hTryEq : evalTry synSdInit synSm
      (bytesOfString (partyAddress .B).name) (BitVec.ofNat 8 (partyAddress .B).device)
      (bytesOfString (partyAddress .A).name) (BitVec.ofNat 8 (partyAddress .A).device)
      (keyToBytes32 synRc) = .ok (synPlaintext, sdAfter, synIdB))
    (hBnd : SessionDataBounded (persistMut synSdInit sdAfter))
    (hDeser : SessionDataDeserBounded (persistMut synSdInit sdAfter))
    (hEncLen : (encodeRecordStructure [] (some (persistMut synSdInit sdAfter))).length ≤ FILE_CAP)
    (hNe : persistMut synSdInit sdAfter ≠ synSdClean) :
    SynRecvRefutes (mkSynHops evalTry persistMut) := by
  let hops := mkSynHops evalTry persistMut
  let fs0 := initFsState (cliProcessInputs synRecvInp)
  let cmd := Cmd.recv (partyAddress .B)
  change cliExecPre (cliRunDom hops) (cliRunEval hops) cmd fs0.entries _ _ ∧ _
  set sdMut := persistMut synSdInit sdAfter
  set rName := bytesOfString (partyAddress .B).name
  set rDev := BitVec.ofNat 8 (partyAddress .B).device
  set lName := bytesOfString (partyAddress .A).name
  set lDev := BitVec.ofNat 8 (partyAddress .A).device
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) synStA1 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr synStA1_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨_, _, _, hsess, hkyb⟩ := syn_init_spec
  have hfs0_eq : fs0.entries = (initFsState (cliProcessInputs
      (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) synStA1 cmd []
        (keyToBytes32 synRc) (wireWhisper :: synSm.serialized)))).entries := by
    dsimp only [fs0, synRecvInp, cmd]; rw [← pqRecvInputsFor_partyAddress]; rfl
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := synStA1) (cmd := cmd)
    (extra := []) (coins := keyToBytes32 synRc) (stdin := wireWhisper :: synSm.serialized)
    hpair nofun (by intro _ h; cases h)
  have hload : evalLoadSession cliStoresSpqrOps.sessDec fs0.entries [] rName rDev =
      some (some ([], some synSdInit)) := by
    rw [hfs0_eq]
    exact evalLoadSession_pqInputsFor hlaws hpair hdom (cmd := cmd) (extra := [])
      (coins := keyToBytes32 synRc) (stdin := wireWhisper :: synSm.serialized)
      nofun (by intro _ h; cases h)
  have hstores := storesEval_pqInputsFor hpair hdom (cmd := cmd) (extra := [])
    (coins := keyToBytes32 synRc) (stdin := wireWhisper :: synSm.serialized)
    nofun (by intro _ h; cases h)
  have hres_own : resolveOwnAddress? fs0.entries [] = some (lName, lDev) := by
    rw [hfs0_eq]; exact hstores.1
  have hpeer : evalPeerIdentity fs0.entries [] rName = some (some synIdB) := by
    rw [hfs0_eq]; exact hstores.2.2.2.1
  have hcl_init := syn_sdInit_bounds.1
  have hsm_bnds := signalMessage_tryFrom_bounds synSm_tryFrom
  have hsm_len := synSm_serialized_len_le
  have hparts_init := sessionDataParts_reachPqFor syn_init_R rfl
  have hsd_of : synSdInit =
      ProtoSessionData.ofSession (pqSessionOf synXA { synGA with session := synInitSession synPA synCk0 synPqr0 }) := by
    dsimp only [synSdInit, ProtoSessionData.ofSession, pqSessionOf]; rw [hsess]
  have hdec_dom : synDecSignalDom evalTry persistMut fs0.entries synSm rName rDev lName lDev
      [] [] [] (keyToBytes32 synRc) := by
    have hsm9 := hsm_bnds.2.1; have hct_le := hsm_bnds.2.2.1
    refine ⟨by decide, by decide,
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .B),
      serviceIdParse_validCliName (validCliAddress_of_pair hpair .A),
      by omega, by omega, by rw [show synSm.pqRatchet = synPqMsg from rfl]; decide,
      by unfold MAX_MALLOC_REQ; omega, by omega,
      by rw [hfs0_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by rw [hfs0_eq]; exact ext_dirValidRead_nil _ _ _ ▸
        hdvr.2.2.2.1 (partyAddress .B) (validCliAddress_of_pair hpair .B) [] nofun,
      by decide, by decide,
      fun bs hg hne => by
        rw [hfs0_eq] at hg
        exact sessDeserBounded_pqInputsFor (cmd := cmd) (extra := []) (coins := keyToBytes32 synRc)
          (stdin := wireWhisper :: synSm.serialized) hlaws hpair hdom
          nofun (by intro _ h; cases h) hg hne,
      synSdInit, synPlaintext, sdAfter, synIdB, hload,
      (by rw [hsd_of]; decide), (by rw [hsd_of]; rfl),
      hparts_init.1, hparts_init.2.1, hparts_init.2.2.1, hparts_init.2.2.2.1,
      (by rw [hsd_of]; exact synSpqrInitA_len_ne_zero synPqr0),
      ⟨.ofSenderChain ⟨synEphA, ⟨synPA.2, 0#32⟩⟩, by rw [hsd_of]; rfl,
        by simp [ProtoChainData.ofSenderChain, PublicKey.serialize],
        by simp [ProtoChainData.ofSenderChain],
        ⟨.ofChainKey ⟨synPA.2, 0#32⟩, rfl, by simp [ProtoChainKeyData.ofChainKey, keyToBytes32]⟩, rfl⟩,
      ⟨.ofReceiverChain ⟨⟨synBundleB.spkPub⟩, some ⟨synCk0, 0#32⟩, []⟩, by rw [hsd_of]; rfl,
        by simp [ProtoChainData.ofReceiverChain, PublicKey.serialize], rfl,
        ⟨.ofChainKey ⟨synCk0, 0#32⟩, rfl, by simp [ProtoChainKeyData.ofChainKey, keyToBytes32]⟩, rfl⟩,
      ⟨.ofModel synXA.pending, by rw [hsd_of]; rfl,
        by simp [ProtoPendingPreKeyData.ofModel, PublicKey.serialize]⟩,
      (by obtain ⟨kp, hkp, hkp_len⟩ := hkyb
          refine ⟨.ofModel kp, ?_, by simp [ProtoPendingKyberData.ofModel, hkp_len]⟩
          rw [hsd_of]; dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hkp]; rfl),
      hcl_init.1, hcl_init.2.1, hcl_init.2.2.1, hTryEq, hpeer,
      hlaws.sessSerBounded_of_bounded [] sdMut (by decide) nofun hBnd, syn_tryHappyDom⟩
  have hdec_eval : synDecSignalEval evalTry persistMut fs0.entries synSm rName rDev lName lDev
      [] [] [] (keyToBytes32 synRc) =
      .ok (synPlaintext, [], [(rName, synIdB.publicKey.serialize)],
        [(addressTextBytes rName rDev, encodeRecordStructure [] (some sdMut))]) := by
    unfold synDecSignalEval; rw [hload]
    have hsv : synSdInit.sessionVersion = 4#32 := by rw [hsd_of]; rfl
    have hver : ((if synSdInit.sessionVersion == 0#32 then 2#32
        else synSdInit.sessionVersion) != synSm.messageVersion.zeroExtend 32) = false := by
      rw [hsv]; rfl
    simp only [hver, Bool.false_eq_true, ↓reduceIte]
    rw [hTryEq, hpeer]; simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
  have hdom2 : cliRunDom hops fs0.entries (.recv rName rDev) {} (2#8 :: synSm.serialized)
      (keyToBytes32 synRc) =
      (DirValidRead fs0.entries [] [] addressFileBytes ∧
        ∀ sm, SignalMessage.tryFrom protoSignalCodec synSm.serialized = .ok sm →
          hops.decSignalDom fs0.entries sm rName rDev lName lDev [] [] [] (keyToBytes32 synRc)) := by
    unfold cliRunDom; rw [hres_own]; rfl
  have hev2 : cliRunEval hops fs0.entries (.recv rName rDev) {} (2#8 :: synSm.serialized)
      (keyToBytes32 synRc) =
      .ok ({ identityOwn := [], identityPeers := [(rName, synIdB.publicKey.serialize)],
             sessions := [(addressTextBytes rName rDev, encodeRecordStructure [] (some sdMut))] },
           synPlaintext) := by
    unfold cliRunEval; rw [hres_own]
    simp only [synSm_tryFrom]; dsimp only [hops, mkSynHops]; rw [hdec_eval]
  have hser_fs : (encodeRecordStructure [] (some sdMut)).length ≤ FS_SAFE_MAX_FILESIZE := by
    unfold FILE_CAP at hEncLen; unfold FS_SAFE_MAX_FILESIZE; omega
  obtain ⟨hcv, hfs_se⟩ := syn_commit_session_at_peer (encodeRecordStructure [] (some sdMut)) hser_fs
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run (rd := cliRunDom hops) (re := cliRunEval hops)
    cmd (partyAddress .B) fs0 (keyToBytes32 synRc) (wireWhisper :: synSm.serialized)
    (validCliAddress_of_pair hpair .B) rfl
    (by simp [keyToBytes32]; exact show 32 ≤ FILE_CAP by decide)
    (by dsimp only [cmdWithinStdinCap, cmd]
        rw [show LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP = stdinCapBytes from rfl]
        exact decide_eq_true synRecv_stdin_within_cap)
    (by simp [cmd, cmdIsSend])
    (by dsimp only [cmdToCallVal, cmdEffInput, wireWhisper]; rw [hdom2]
        refine ⟨by rw [hfs0_eq]; exact hdvr.1 [] nofun, fun sm' htf => ?_⟩
        rw [synSm_tryFrom] at htf; injection htf with hsm'; subst hsm'; exact hdec_dom)
    (by intro st' out hok
        dsimp only [cmdToCallVal, cmdEffInput, wireWhisper] at hok; rw [hev2] at hok
        injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩; exact hcv)
  refine ⟨hpre, ?_⟩
  rw [hev]; dsimp only [cmdToCallVal, cmdEffInput, wireWhisper]; rw [hev2]
  dsimp only; rw [syn_pqRecvWhisperModel_eq]
  unfold pqxdhExpectedOutcome observe; dsimp only [Option.map]
  intro hEq; injection hEq with _ _ hFiles
  have hAt := congrFun hFiles (sessionFile (partyAddress .B))
  rw [hfs_se, syn_clean_outcome_session_file] at hAt; injection hAt with hBytes
  have hDecMut := sessDec_encodeRecordStructure [] (some sdMut)
    (by decide) nofun hEncLen (fun _ h => by injection h with h'; subst h'; exact hDeser)
  have hDecClean := sessDec_encodeRecordStructure [] (some synSdClean)
    (by decide) nofun (Nat.le_trans syn_sdClean_info.2.2.1 (by decide))
    (fun _ h => by injection h with h'; subst h'; exact syn_sdClean_info.2.1)
  have hDecEq := congrArg sessDec hBytes
  rw [hDecMut, hDecClean] at hDecEq
  injection hDecEq with hp; have hOpt := (Prod.mk.inj hp).2; injection hOpt with hSdEq
  exact hNe hSdEq

/-- Pure witness theorem for `Synthetic/Bug12` (`synthetic-decrypt-clone-not-persisted`). -/
theorem bug12_recv_exec_and_ne : SynRecvRefutes bug12Hops := by
  refine syn_recv_exec_and_ne
    (evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synProtocolOps)
    (fun sd _ => sd) synSdClean syn_evalTryClean_eq
    syn_sdInit_bounds.1 syn_sdInit_bounds.2.1 syn_sdInit_bounds.2.2 fun hEq => ?_
  have hp := congrArg ProtoSessionData.pendingPreKey hEq
  dsimp only [synSdInit, synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession] at hp
  rw [syn_init_spec.2.2.2.1] at hp; cases hp

/-- Pure witness theorem for `Synthetic/Bug11` (`synthetic-dh-ratchet-no-send-step`). -/
theorem bug11_recv_exec_and_ne : SynRecvRefutes bug11Hops := by
  refine syn_recv_exec_and_ne
    (evalTryDecryptBug11 realCrypto.F realPqxdhPrims.K synProtocolOps)
    (fun _ sd' => sd') synSdBug11 syn_evalTryBug11_eq
    syn_sdBug11_bounds.1 syn_sdBug11_bounds.2.1 syn_sdBug11_bounds.2.2 fun hEq => ?_
  have hsc := congrArg ProtoSessionData.senderChain hEq
  dsimp only [synSdBug11, synSdClean, ProtoSessionData.ofSession, pqSessionOf, synCleanSession] at hsc
  injection hsc with hch
  have hpk := congrArg (PublicKey.deserialize ∘ ProtoChainData.senderRatchetKey) hch
  dsimp only [Function.comp_def, ProtoChainData.ofSenderChain] at hpk
  rw [publicKey_deserialize_serialize, publicKey_deserialize_serialize] at hpk
  injection hpk with hpub; exact synNewSenderKp_pub_ne_ephA hpub.symm

/-- Pure witness theorem for `Synthetic/Bug03` (`synthetic-recv-chain-priv-retained`). -/
theorem bug03_recv_exec_and_ne : SynRecvRefutes bug03Hops := by
  refine syn_recv_exec_and_ne
    (evalTryDecryptBug03 realCrypto.F realPqxdhPrims.K synProtocolOps)
    (fun _ sd' => sd') synSdBug03 syn_evalTryBug03_eq
    syn_sdBug03_bounds.1 syn_sdBug03_bounds.2.1 syn_sdBug03_bounds.2.2 fun hEq => ?_
  have hrcs := congrArg (fun sd => (sd.receiverChains[1]?.map (·.senderRatchetKeyPrivate.length))) hEq
  simp [synSdBug03, synSdClean, ProtoSessionData.ofSession, pqSessionOf,
    synCleanSession, setNthRecvChainPriv, ProtoChainData.ofReceiverChain] at hrcs

/-- Whenever `synProtocolOps.trExtract sd selfSession` succeeds with `tr`, decoding
`sd.remoteIdentityPublic` produces `tr.remoteIdentityKey`. -/
theorem trExtract_ok_remoteIk {sd : ProtoSessionData} {selfSession : Bool}
    {tr : TripleRatchet (List (BitVec 8))}
    (htr : synProtocolOps.trExtract sd selfSession = .ok tr) :
    decodeIdentityKey sd.remoteIdentityPublic = .ok tr.remoteIdentityKey := by
  change LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract sd selfSession = .ok tr at htr
  unfold LibsignalBinary.Proofs.Protocol.TripleRatchet10a.trExtract at htr
  split at htr; swap; · nomatch htr
  split at htr; · nomatch htr
  split at htr; · nomatch htr
  cases hrem : LibsignalBinary.Proofs.Protocol.TripleRatchet4.protoRemoteIkDecode
      sd.remoteIdentityPublic with
  | error _ => rw [hrem] at htr; nomatch htr
  | ok opt =>
    cases opt with
    | none => rw [hrem] at htr; nomatch htr
    | some rik =>
      rw [hrem] at htr; injection htr with htr_eq; subst htr_eq
      unfold LibsignalBinary.Proofs.Protocol.TripleRatchet4.protoRemoteIkDecode at hrem
      split at hrem; · cases hrem
      cases hdec : LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey
          sd.remoteIdentityPublic with
      | error _ => simp [hdec, Except.map] at hrem
      | ok k =>
        simp [hdec, Except.map] at hrem
        change LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf.decodeIdentityKey
          sd.remoteIdentityPublic = .ok rik
        rw [hdec, hrem]

/-- Clean `evalTryDecryptWithState` preserves `remoteIdentityPublic` and decodes it to `rik`. -/
theorem evalTryDecryptClean_rik
    (sd : ProtoSessionData) (sm0 : SignalMessage) (rNm : List (BitVec 8)) (rDv : BitVec 8)
    (lNm : List (BitVec 8)) (lDv : BitVec 8) (tp pt : List (BitVec 8))
    (sd' : ProtoSessionData) (rik : IdentityKey)
    (hev : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synProtocolOps
      sd sm0 rNm rDv lNm lDv tp = .ok (pt, sd', rik)) :
    sd'.remoteIdentityPublic = sd.remoteIdentityPublic ∧
    decodeIdentityKey sd.remoteIdentityPublic = .ok rik := by
  obtain ⟨tr, htr, hrik_tr, hrem_sd'⟩ := evalTryDecryptWithState_ok_trExtract hev
  exact ⟨hrem_sd', hrik_tr ▸ trExtract_ok_remoteIk htr⟩

/-- `evalTryDecryptBug11` preserves `remoteIdentityPublic` and decodes it to `rik`. -/
theorem evalTryDecryptBug11_rik
    (sd : ProtoSessionData) (sm0 : SignalMessage) (rNm : List (BitVec 8)) (rDv : BitVec 8)
    (lNm : List (BitVec 8)) (lDv : BitVec 8) (tp pt : List (BitVec 8))
    (sd' : ProtoSessionData) (rik : IdentityKey)
    (hev : evalTryDecryptBug11 realCrypto.F realPqxdhPrims.K synProtocolOps
      sd sm0 rNm rDv lNm lDv tp = .ok (pt, sd', rik)) :
    sd'.remoteIdentityPublic = sd.remoteIdentityPublic ∧
    decodeIdentityKey sd.remoteIdentityPublic = .ok rik := by
  unfold evalTryDecryptBug11 at hev; dsimp only at hev
  cases htr : synProtocolOps.trExtract sd (ratchetIsSelfSend sd lNm rNm) with
  | error _ => rw [htr] at hev; nomatch hev
  | ok tr =>
    rw [htr] at hev; dsimp only at hev
    repeat (split at hev <;> try simp only [reduceCtorEq] at hev)
    injection hev with hEq; rcases Prod.mk.inj hEq with ⟨_, hR⟩
    rcases Prod.mk.inj hR with ⟨rfl, rfl⟩
    exact ⟨rfl, trExtract_ok_remoteIk htr⟩

/-- `evalTryDecryptBug03` preserves `remoteIdentityPublic` and decodes it to `rik`. -/
theorem evalTryDecryptBug03_rik
    (sd : ProtoSessionData) (sm0 : SignalMessage) (rNm : List (BitVec 8)) (rDv : BitVec 8)
    (lNm : List (BitVec 8)) (lDv : BitVec 8) (tp pt : List (BitVec 8))
    (sd' : ProtoSessionData) (rik : IdentityKey)
    (hev : evalTryDecryptBug03 realCrypto.F realPqxdhPrims.K synProtocolOps
      sd sm0 rNm rDv lNm lDv tp = .ok (pt, sd', rik)) :
    sd'.remoteIdentityPublic = sd.remoteIdentityPublic ∧
    decodeIdentityKey sd.remoteIdentityPublic = .ok rik := by
  unfold evalTryDecryptBug03 at hev
  cases hcl : evalTryDecryptWithState realCrypto.F realPqxdhPrims.K synProtocolOps
      sd sm0 rNm rDv lNm lDv tp with
  | panic | err => rw [hcl] at hev; nomatch hev
  | ok v =>
    rcases v with ⟨pt0, sd0, rik0⟩; rw [hcl] at hev; dsimp only at hev
    have hclean := evalTryDecryptClean_rik sd sm0 rNm rDv lNm lDv tp pt0 sd0 rik0 hcl
    repeat (split at hev)
    all_goals (injection hev with hEq; rcases Prod.mk.inj hEq with ⟨_, hR⟩; rcases Prod.mk.inj hR with ⟨rfl, rfl⟩; exact hclean)

/-- Shared `ratchetStack ≤ synHrmStack` bound for `cliMkMallocngGib2` (`mallocStack = 4880`,
`freeStack = 1680`). -/
theorem syn_ratchet_stack_le {onExit : Arm64.Process.ProcessOutcome → Prop}
    {pl : AtomSep.ObjLink.LinkPlacement} (m : VerifiedLibraries.Mallocng.MallocngIface onExit pl)
    (hm1 : m.mallocStackNeed = 4880) (hm2 : m.freeStackNeed = 1680) :
    ratchetStack m.mallocStackNeed m.freeStackNeed synProtocolOps cliStoresSpqrOps ≤ synHrmStack := by
  dsimp only [ratchetStack, synHrmStack, hrmStackMax]
  exact Nat.le_trans (by omega) (Nat.le_max_right _ _)

end BugInjection.Proofs.Computational.SynRatchet.WhisperRefute
