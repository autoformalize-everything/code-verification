/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
public import Symbolic.Specifications.Security.Model
import Symbolic.Proofs.Tests.Refinement.Cli.RecvWhisperNonVacuityBase
import Symbolic.Proofs.Tests.Refinement.Cli.ExternWitness
import Symbolic.Proofs.Refinement.Composed.Cli.ParD7PureGates
import Symbolic.Proofs.Refinement.Composed.Cli.SDet
import Symbolic.Proofs.Refinement.Composed.Cli.Transfer
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateDir
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateDirAux
import LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPoint
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# CLI-Realizable Harvest-Now-Decrypt-Later Witness

Exhibits a guarded CLI trace from provisioned directories under `PqModelRel` containing a
post-handshake `breakDH` and `invertDH` event whose symbolic `Explains` witness completes a
handshake (`AliceDone`), subsequently logs `BrokenDH`, and satisfies `HNDLPremise`. This shows that
`HNDLQuery` in `AllSecurityQueriesHoldOnHwTrace` is non-vacuous once quantum break and inversion
events are allowed.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Model.ExplanationTightness.CliHndlWitness

open CryptoProofLib.Refinement (ByteString ExternInterpretation)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (KeyPair initializeInitiatorSession rootCreateChain)
open CryptoGames.Ratchet (clampScalar createChain)
open CryptoVerification.E2E
  (LocalIdentity PEParams PreKeyBundleFields ResponderPreKeySecrets blockLevelPrims djbKey honestBundle
   initiateInput initiateKemCoins initiateState initiateTapeLen keyPairOf modelPrims ofU8 u8Vec vecU8)
open CryptoVerification.SignalSession
  (Inputs PqParty bundleDir encodeDir filesOf pqInitInputs pqInitModel pqxdhExpectedOutcome
   publicBundleOf)
open DY (ExecTrace)
open DY.Comparse
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent EnvEvent RunEvent)
open DY.Libsignal.Refinement (aesCbcDecryptSymbol aesCbcEncryptSymbol sha256CompressFunction)
open DY.Libsignal.PQXDH (AliceHandshakeOut BundleHandles HNDLPremise PQXDHEvent brokenDHB)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
  (EnvMatches Explains Ghost GhostAndSemMatchSetup GhostWF HonestBundle MatchesEventsAt
   OpaqueSymbolSemantics ProtocolSetup ProtocolSetupWF RunMatches Step StepsStateFaithful VisEntry
   aliceVis clamp concretizeAll concretizeKemPk concretizeSign ecKey gamma gamma' invertEntry
   kyberCoinEntries kyberDecapsBytes kyberKey lastSent le32 leBytes nextBundleIds pubBytes randTerm
   received rngEntry runSteps runTrace runWrapped secretBytes setupPublic setupRandomsAt setupTrace slice
   stepIn stepView vec32 x25519UCoord)
open DY.Libsignal.Composed.Refinement.Cli
  (BobCallAllowed CliCall CliTraces CliTurn ExternContractsHoldCli InputsEquiv InputsFor InvertsGuarded
   ModelAgree PqModelRel StdinBounded ValidCall bundleBlob bundleFilesFlat_publicBundleOf commonFiles
   initDirs parseBundleFiles_publicBundleOf peerOf runEventOf runInput sdet)
open DY.Libsignal.Composed.Refinement.Cli.SDet (RegularFileList filesOf_append_of_regular
  mem_of_filesOf_eq_some regularFileList_bundle_files regularFileList_coins
  regularFileList_encodeDir regularFileList_pqInitInputs)
open Symbolic.Proofs.Swarm.WIT.Pure (exampleAgreement exampleAgreement_of_not_low exampleBasepoint
  exampleBasepoint_not_low example_result length_exampleAgreement uOf_exampleBasepoint
  witnessInterpretation witnessLength)
open Symbolic.Proofs.Tests.Refinement.Cli (cliWitnessInterp cliWitnessInterp_contracts
  cliWitnessInterp_cryptoEquationsHold idBlock)
open Symbolic.Proofs.Tests.Refinement.Cli.NonVacuityHelpers (nvSigZero64 nvX ofU8_toU8 u8Vec_vecU8)
open Symbolic.Swarm.COMPOSED.CompTrace (at?_le_some eventLoggedAt_append_other
  eventLoggedAt_append_same eventLoggedAt_mono eventLogged_append_other_iff
  eventLogged_append_same_iff eventLogged_here eventLogged_mono)
open Symbolic.Swarm.CREF (iniAliceStartTr)
open Symbolic.Swarm.CREF.Cli (pubBytes_eq_keyPairOf_of_modelAgree secretBytes_1_length
  secretBytes_2_length)
open Symbolic.Swarm.CREF.Cli.Slots (AliceDirState aliceInitPqParty alicePqParty_aliceInitPqParty
  alicePqParty_trusts_iff bundleBlob_publicBundleOf_length commonFiles_alice_bounded
  encodeDir_aliceInitPqParty entropyBytes_initiateDrawsOfCoins initiateDrawsOfCoins
  initiateDrawsOfCoins_flatten initiateDrawsOfCoins_getD_0 initiateDrawsOfCoins_getD_33
  initiateDrawsOfCoins_lengths initiateDrawsOfCoins_nonempty pqInitInputs_files_eq
  wfPq_aliceInitPqParty)
open Symbolic.Swarm.CREF.TR (setupTr1 setupTr2 setupTr3 setupTr4)

/-! ## Concrete Machine-Free Interpretation, Model Parameters, and Setup -/

private abbrev hndlInterp : ExternInterpretation := cliWitnessInterp
private abbrev repVec (n : Nat) (x : BitVec 8) : List.Vector (BitVec 8) n :=
  ⟨List.replicate n x, List.length_replicate⟩

private def hndlP : PEParams where
  C := {
    F := sha256CompressFunction hndlInterp, E := idBlock, D := idBlock,
    X := fun a b => ⟨exampleAgreement a.toList b.toList, length_exampleAgreement a.toList b.toList⟩,
    pubKey := fun a => ⟨exampleAgreement a.toList exampleBasepoint, length_exampleAgreement a.toList exampleBasepoint⟩
  }
  Q := {
    F512 := fun _ _ => List.Vector.replicate 8 0#64,
    encaps := fun _ _ => (repVec 1568 0#8, repVec 32 0#8), decaps := fun _ _ => repVec 32 0#8,
    K := {
      keyPair := fun _ => repVec 2400 0#8,
      encaps1 := fun _ _ => some (repVec 960 0#8, repVec 2080 0#8, repVec 32 0#8),
      encaps2 := fun _ _ => repVec 128 0#8, decaps := fun _ _ _ => repVec 32 0#8, validPk := fun _ _ => true
    }
  }

private theorem hndlInterp_of_witnessLength {s : String} {n : Nat}
    (hw : witnessLength s = some n) (args : List ByteString) :
    hndlInterp s args = some (List.replicate n 0#8) := by
  have he : s ≠ aesCbcEncryptSymbol := by rintro rfl; cases hw
  have hd : s ≠ aesCbcDecryptSymbol := by rintro rfl; cases hw
  simp [hndlInterp, cliWitnessInterp, he, hd, witnessInterpretation, hw]

private theorem hndlP_modelAgree : ModelAgree hndlInterp hndlP := by
  refine ⟨rfl, fun _ _ _ _ _ => by simp only [hndlInterp, cliWitnessInterp, ↓reduceIte]; rfl,
    fun _ _ _ _ _ => by simp only [hndlInterp, cliWitnessInterp, show aesCbcDecryptSymbol ≠ aesCbcEncryptSymbol by decide, ↓reduceIte]; rfl,
    fun _ _ => by
      simp only [hndlInterp, cliWitnessInterp,
        show DY.Libsignal.Refinement.x25519AgreementSymbol ≠ aesCbcEncryptSymbol by decide,
        show DY.Libsignal.Refinement.x25519AgreementSymbol ≠ aesCbcDecryptSymbol by decide, ↓reduceIte]
      rfl,
    fun _ => by
      simp only [hndlInterp, cliWitnessInterp,
        show DY.Libsignal.Refinement.x25519PublicKeySymbol ≠ aesCbcEncryptSymbol by decide,
        show DY.Libsignal.Refinement.x25519PublicKeySymbol ≠ aesCbcDecryptSymbol by decide, ↓reduceIte]
      rfl,
    fun _ _ => by rw [hndlInterp_of_witnessLength (n := 1600) (by decide)]; exact congrArg some (List.replicate_add 1568 32 0#8),
    fun _ _ => by rw [hndlInterp_of_witnessLength (n := 32) (by decide)]; rfl⟩

private def hndlFresh (t n : Nat) : HwBytes :=
  if 22 ≤ t ∧ n = 32 then List.replicate 32 5#8 else BitVec.ofNat 8 t :: List.replicate (n - 1) 0

private theorem hndlFresh_length (t n : Nat) (hn : n ≠ 0) : (hndlFresh t n).length = n := by
  unfold hndlFresh; split_ifs with h <;> [simp [h.2]; (simp; omega)]

private def hndlSem : OpaqueSymbolSemantics where
  init := fun _ _ => []; chainKey := fun _ _ _ => []; sendState := fun _ _ => []; sendKey := fun _ _ => []
  sendMsg := fun _ _ => []; recvState := fun _ _ => []; recvKey := fun _ _ => []
  kemPk := fun _ => List.replicate 1568 0#8; kemDecap := fun _ _ => List.replicate 32 0#8
  vk := fun _ => []; sign := fun _ _ _ => 1#8 :: List.replicate 63 0#8

private def hndlGhost : Ghost where σ := hndlFresh; addr := fun _ => []

private def hndlRecords : ProtocolSetup where
  alice := "alice"; bob := "bob"; withOpk := false; regIdA := 10#32; regIdB := 20#32
  spkId := 1#32; kpkId := 2#32; opkId := 0#32; kyberSecB := List.replicate 3169 0#8
  fresh := hndlFresh; opaqueBytes := gamma hndlInterp hndlSem hndlGhost

private theorem hndlRecords_ne : hndlRecords.alice ≠ hndlRecords.bob := by decide

private theorem hndl_gamma_kemPk (sk : DY.Bytes) :
    gamma hndlInterp hndlSem hndlGhost (DY.PQKem.kemPk sk) = List.replicate 1568 0#8 := by
  unfold gamma gamma'
  show ((({sk} : DY.PQKem.Pk.SubF DY.Bytes).pack).rec (concretizeAll hndlInterp hndlSem hndlGhost)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeKemPk hndlSem) (concretizeAll hndlInterp hndlSem hndlGhost)]; rfl

private theorem hndl_gamma_sign (sk n m : DY.Bytes) :
    gamma hndlInterp hndlSem hndlGhost (DY.Signature.sign sk n m) = 1#8 :: List.replicate 63 0#8 := by
  unfold gamma gamma'
  show ((({sk, nonce := n, msg := m} : DY.Signature.Sign.SubF DY.Bytes).pack).rec
    (concretizeAll hndlInterp hndlSem hndlGhost)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeSign hndlSem) (concretizeAll hndlInterp hndlSem hndlGhost)]; rfl

private theorem hndlRecords_opaque_5 : hndlRecords.opaqueBytes (setupPublic hndlRecords 5) = 1#8 :: List.replicate 63 0#8 := by
  rw [Symbolic.Swarm.CREF.b1_setupPublic_5 hndlRecords hndlRecords_ne]; exact hndl_gamma_sign _ _ _
private theorem hndlRecords_opaque_6 : hndlRecords.opaqueBytes (setupPublic hndlRecords 6) = List.replicate 1568 0#8 := by
  rw [Symbolic.Swarm.CREF.b1_setupPublic_6 hndlRecords hndlRecords_ne]; exact hndl_gamma_kemPk _
private theorem hndlRecords_opaque_7 : hndlRecords.opaqueBytes (setupPublic hndlRecords 7) = 1#8 :: List.replicate 63 0#8 := by
  rw [Symbolic.Swarm.CREF.b1_setupPublic_7 hndlRecords hndlRecords_ne]; exact hndl_gamma_sign _ _ _

private theorem hndlRecords_wf : ProtocolSetupWF hndlRecords := by
  have hR : setupRandomsAt hndlRecords = [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
    rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq hndlRecords hndlRecords_ne]; rfl
  refine ⟨hndlRecords_ne, fun p hp => ?_, ?_, ?_, ?_, ?_, List.length_replicate, ?_⟩
  · rw [hR] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [hndlRecords]; exact hndlFresh_length _ _ (by decide))
  · rw [hR]; show [hndlFresh 0 32, hndlFresh 5 32, hndlFresh 10 32, hndlFresh 11 64, hndlFresh 16 64, hndlFresh 17 64].Nodup; decide
  · dsimp only [ProtocolSetup.spkSigTerm]; rw [hndlRecords_opaque_5]; simp
  · dsimp only [ProtocolSetup.pqpkPubTerm]; rw [hndlRecords_opaque_6]; exact List.length_replicate
  · dsimp only [ProtocolSetup.pqpkSigTerm]; rw [hndlRecords_opaque_7]; simp
  · dsimp only [ProtocolSetup.pqpkPubTerm]; rw [hndlRecords_opaque_6]
    show slice (List.replicate 3169 0#8) 1537 1568 = List.replicate 1568 0#8
    unfold slice; rw [List.drop_replicate, List.take_replicate]; rfl

private theorem hndlCompat : GhostAndSemMatchSetup hndlInterp hndlRecords hndlSem hndlGhost :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => by unfold kyberDecapsBytes; rw [hndlInterp_of_witnessLength (n := 32) (by decide)]; rfl⟩

/-! ## Concrete CLI `init` Call, `PqModelRel`, `CliTraces`, and `InvertsGuarded` -/

private def hndlStA0 : PqParty := aliceInitPqParty hndlInterp hndlRecords
private def hndlMeB : LocalIdentity := ⟨vec32 (secretBytes hndlRecords 1), hndlRecords.regIdB⟩
private def hndlKeysB : ResponderPreKeySecrets where
  spkId := hndlRecords.spkId; spkPriv := vec32 (secretBytes hndlRecords 2); kpkId := hndlRecords.kpkId
  kpkPub := repVec 1568 0#8; kpkSec := repVec 3168 0#8; opk := none
private def hndlBundleB : PreKeyBundleFields := honestBundle hndlP.C hndlMeB hndlKeysB nvSigZero64 nvSigZero64
private def hndlTape : List.Vector (BitVec 8) initiateTapeLen := repVec initiateTapeLen 5#8

private theorem hndlBundleB_idPub : hndlBundleB.idPub.toList = pubBytes hndlInterp (secretBytes hndlRecords 1) := by
  dsimp only [hndlBundleB, honestBundle, hndlMeB]
  rw [← pubBytes_eq_keyPairOf_of_modelAgree hndlP_modelAgree,
    Proofs.libsignal.Hooks2.vec32_toList_of_length_32' _ (secretBytes_1_length hndlRecords_wf)]

private theorem hndlBundleB_spkPub : hndlBundleB.spkPub.toList = pubBytes hndlInterp (secretBytes hndlRecords 2) := by
  dsimp only [hndlBundleB, honestBundle, hndlKeysB]
  rw [← pubBytes_eq_keyPairOf_of_modelAgree hndlP_modelAgree,
    Proofs.libsignal.Hooks2.vec32_toList_of_length_32' _ (secretBytes_2_length hndlRecords_wf)]

private theorem hndlBundleB_honest :
    HonestBundle hndlInterp hndlRecords (bundleBlob (publicBundleOf hndlBundleB)) := by
  have heq : publicBundleOf hndlBundleB =
      Symbolic.Proofs.Tests.Refinement.Cli.honestPublicBundle hndlInterp hndlRecords := by
    unfold publicBundleOf Symbolic.Proofs.Tests.Refinement.Cli.honestPublicBundle
    have h1 : djbKey hndlBundleB.idPub = ecKey (pubBytes hndlInterp (secretBytes hndlRecords 1)) := by
      dsimp only [djbKey, ecKey]; rw [hndlBundleB_idPub]
    have h2 : djbKey hndlBundleB.spkPub = ecKey (pubBytes hndlInterp (secretBytes hndlRecords 2)) := by
      dsimp only [djbKey, ecKey]; rw [hndlBundleB_spkPub]
    have h3 : CryptoVerification.E2E.kyberKey hndlBundleB.kpkPub =
        kyberKey (hndlRecords.opaqueBytes (setupPublic hndlRecords 6)) := by
      dsimp only [hndlBundleB, honestBundle, hndlKeysB, CryptoVerification.E2E.kyberKey, repVec, kyberKey]
      rw [hndlRecords_opaque_6]; rfl
    have h4 : hndlBundleB.spkSig.toList = hndlRecords.opaqueBytes (setupPublic hndlRecords 5) := by
      dsimp only [hndlBundleB, honestBundle, nvSigZero64]; rw [hndlRecords_opaque_5]; rfl
    have h5 : hndlBundleB.kpkSig.toList = hndlRecords.opaqueBytes (setupPublic hndlRecords 7) := by
      dsimp only [hndlBundleB, honestBundle, nvSigZero64]; rw [hndlRecords_opaque_7]; rfl
    rw [h1, h2, h3, h4, h5]; rfl
  rw [heq]
  exact (Symbolic.Proofs.Tests.Refinement.Cli.honestBundleDir_honestPublicBundle
    cliWitnessInterp_cryptoEquationsHold hndlRecords_wf).2

private theorem exampleAgreement_pub_ne_zero (a b : HwBytes) :
    exampleAgreement a (exampleAgreement b exampleBasepoint) ≠ List.replicate 32 0#8 := fun h => by
  let w₁ := 2 + (9 + DY.X25519.leValue ((clamp b).map BitVec.toNat)) % 2 ^ 200
  have hw₁ := example_result w₁ (by omega) (by omega)
  rw [exampleAgreement_of_not_low b exampleBasepoint exampleBasepoint_not_low, uOf_exampleBasepoint,
    exampleAgreement_of_not_low a (leBytes 32 w₁) hw₁.2, hw₁.1] at h
  have hw₂ := (example_result (2 + (w₁ + DY.X25519.leValue ((clamp a).map BitVec.toNat)) % 2 ^ 200) (by omega) (by omega)).1
  rw [h, show x25519UCoord (List.replicate 32 0#8) = 0 by decide] at hw₂; omega

set_option maxRecDepth 8192 in
private theorem sigVerify_hndl_sigZero64 (msg : List UInt8) :
    (modelPrims nvX hndlP).sigVerify (vecU8 hndlBundleB.idPub) msg (vecU8 nvSigZero64) = true := by
  let edP : VerifiedLibraries.Common.EdPoint :=
    ⟨33304128707865079652137154594158750135640529194297972700686322598875833255992,
     9649340769776349618630915417390658987772498722136713669954798667326094136659⟩
  have hmont : LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPoint.montLiftEd
      hndlBundleB.idPub 0#8 = some edP := by
    rw [show hndlBundleB.idPub = (keyPairOf hndlP.C (vec32 (hndlFresh 5 32))).publicKey.bytes by
      dsimp only [hndlBundleB, honestBundle, hndlMeB]; unfold secretBytes
      rw [Symbolic.Swarm.CREF.b1_setupRandomsAt_eq hndlRecords hndlRecords_ne]; rfl]
    exact (LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPoint.montLiftEd_eq_some_of_witness
      (uNat := 11) (inv1my := 6) (P := edP)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
      _ 0#8 (by decide) (by decide)
  exact Symbolic.Proofs.Tests.Refinement.Cli.NonVacuityHelpers.sigVerify_sigZero64_of_zeroSha512
    nvX hndlP hndlBundleB.idPub edP
    ((LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPoint.signalMontLiftEd_eq _ 0#8).trans hmont)
    (fun _ _ => by unfold SignalPqxdh.sha512Step; dsimp only [blockLevelPrims, hndlP]; decide) msg

set_option maxRecDepth 8192 in
private theorem hndl_pqInitModel_ok : ∃ st1, pqInitModel nvX hndlP hndlStA0 hndlBundleB hndlTape = some (some (st1, [])) := by
  have hX1 : ∀ (a b : List.Vector (BitVec 8) 32), (hndlP.C.X a b).toList = exampleAgreement a.toList b.toList :=
    fun _ _ => rfl
  have hX2 : ∀ (b : List.Vector (BitVec 8) 32),
      (keyPairOf hndlP.C b).publicKey.bytes.toList = exampleAgreement (clampScalar b).toList exampleBasepoint :=
    fun _ => rfl
  have hxne : ∀ (x : List UInt8) (v : List.Vector (BitVec 8) 32),
      ((modelPrims nvX hndlP).x25519 x (vecU8 (keyPairOf hndlP.C v).publicKey.bytes) != List.replicate 32 0) = true :=
    fun x v => by
      rw [bne_iff_ne]; dsimp only [modelPrims, blockLevelPrims]; rw [u8Vec_vecU8]; intro h
      have h' : (hndlP.C.X (clampScalar (u8Vec 32 x)) (keyPairOf hndlP.C v).publicKey.bytes).toList =
          List.replicate 32 0#8 := by
        have h1 := congrArg ofU8 h; dsimp only [vecU8] at h1; rw [ofU8_toU8] at h1; exact h1.trans rfl
      rw [hX1, hX2] at h'; exact exampleAgreement_pub_ne_zero _ _ h'
  have hkeys : ∃ dk hdr, SignalPqxdh.Model.initiateKeys (modelPrims nvX hndlP)
      (initiateInput hndlP hndlStA0.me hndlBundleB hndlTape) = some (dk, hdr) := by
    dsimp only [initiateInput]
    rw [show hndlBundleB.opk = none from rfl, show hndlBundleB.kpkPub = repVec 1568 0#8 from rfl,
      show hndlBundleB.spkSig = nvSigZero64 from rfl, show hndlBundleB.kpkSig = nvSigZero64 from rfl]
    dsimp only [Option.map]; unfold SignalPqxdh.Model.initiateKeys
    simp only [«guard», bind, Bind.bind, Option.bind, pure, Pure.pure, Option.map, ↓reduceIte,
      sigVerify_hndl_sigZero64,
      show (modelPrims nvX hndlP).kemEncaps (vecU8 (repVec 1568 0#8)) (vecU8 (initiateKemCoins hndlTape)) =
        some (vecU8 (repVec 32 0#8), vecU8 (repVec 1568 0#8)) from rfl, SignalPqxdh.dhOptNonZero]
    dsimp only [hndlBundleB, honestBundle]; simp only [hxne, ↓reduceIte]; exact ⟨_, _, rfl⟩
  obtain ⟨dk, hdr, hkeys_eq⟩ := hkeys
  have htrust : hndlStA0.trusts ⟨⟨hndlBundleB.idPub⟩⟩ = true :=
    (alicePqParty_trusts_iff (alicePqParty_aliceInitPqParty hndlInterp hndlRecords)
      cliWitnessInterp_cryptoEquationsHold hndlBundleB).mpr hndlBundleB_idPub
  unfold pqInitModel initiateState
  simp only [htrust, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hkeys_eq]
  unfold initializeInitiatorSession rootCreateChain createChain
  have hcc : (hndlP.C.X (clampScalar (KeyPair.generate hndlP.C (bytesToKey32
      ((hndlTape.toList.drop 160).take 32))).privateKey.bytes) hndlBundleB.spkPub).toList ≠ List.replicate 32 0#8 :=
    fun h => by
      rw [show hndlBundleB.spkPub = (keyPairOf hndlP.C hndlKeysB.spkPriv).publicKey.bytes from rfl, hX1, hX2] at h
      exact exampleAgreement_pub_ne_zero _ _ h
  simp only [bind, Except.bind, pure, Except.pure, hcc, ↓reduceIte]; exact ⟨_, rfl⟩

private def hndlCall : CliCall where
  party := hndlRecords.alice; cmd := .init (peerOf hndlRecords hndlRecords.alice) bundleDir
  bundle := (publicBundleOf hndlBundleB).files bundleDir; stdin := []; coins := hndlTape.toList
private def hndlInputs : Inputs := pqInitInputs hndlP hndlStA0 hndlBundleB hndlTape
private def hndlSkA : HwBytes := secretBytes hndlRecords 0
private def hndlPkA : HwBytes := pubBytes hndlInterp hndlSkA
private def hndlInitEv : RunEvent := runEventOf hndlCall (some (0, []))
private def hndlEvs : List CliEvent := [.run hndlInitEv, .env .breakDH, .env (.invertDH hndlPkA hndlSkA)]

private theorem hndl_cliTraces : CliTraces (PqModelRel hndlInterp hndlP) hndlInterp hndlRecords
    (CliTurn.init (initDirs hndlInterp hndlRecords)) hndlEvs := by
  have hEq := cliWitnessInterp_cryptoEquationsHold; have hwf := hndlRecords_wf
  have henc : encodeDir hndlP hndlStA0 = commonFiles hndlInterp hndlRecords hndlRecords.alice :=
    encodeDir_aliceInitPqParty hndlP_modelAgree hEq hwf
  have hreg_dir := regularFileList_encodeDir hndlP hndlStA0
  have hreg_base : RegularFileList (commonFiles hndlInterp hndlRecords hndlRecords.alice) := henc ▸ hreg_dir
  have hdirs : (CliTurn.init (initDirs hndlInterp hndlRecords)).dirs hndlRecords.alice =
      filesOf (commonFiles hndlInterp hndlRecords hndlRecords.alice) := by simp [CliTurn.init, initDirs]
  have halice_dir : AliceDirState hndlInterp hndlP hndlRecords
      ((CliTurn.init (initDirs hndlInterp hndlRecords)).dirs hndlRecords.alice) hndlStA0 :=
    ⟨alicePqParty_aliceInitPqParty hndlInterp hndlRecords, wfPq_aliceInitPqParty hndlP_modelAgree hEq hwf, by rw [hdirs, henc]⟩
  have hnext : ValidCall hndlInterp hndlRecords (CliTurn.init (initDirs hndlInterp hndlRecords)) hndlCall := by
    dsimp only [ValidCall, StdinBounded, BobCallAllowed, hndlCall]
    refine ⟨List.length_replicate, trivial, fun path b hb => ?_, (fun h => nomatch h), rfl, rfl, rfl, rfl,
      by rw [AliceDirState.records_eq hndlP_modelAgree hEq hwf halice_dir]; rfl,
      bundleFilesFlat_publicBundleOf hndlBundleB, fun b hb => ?_⟩
    · rw [hdirs] at hb; obtain ⟨f, hf, _, rfl⟩ := mem_of_filesOf_eq_some hreg_base hb
      exact commonFiles_alice_bounded hEq hwf f hf
    · rw [parseBundleFiles_publicBundleOf, Option.some.injEq] at hb
      subst hb; exact hndlBundleB_honest
  have hreg_all := regularFileList_pqInitInputs hndlP hndlStA0 hndlBundleB hndlTape
  have hinp : InputsFor hndlCall ((CliTurn.init (initDirs hndlInterp hndlRecords)).dirs hndlCall.party) hndlInputs := by
    refine ⟨by dsimp only [hndlInputs, pqInitInputs, CryptoVerification.SignalSession.pqInputs, hndlStA0, aliceInitPqParty, hndlCall]
               rw [Symbolic.Swarm.CREF.Cli.peerOf_eq_addrE_other, Symbolic.Swarm.CREF.Cli.partyOf_alice],
      rfl, rfl, fun p _ => by
        dsimp only [hndlCall] at *; rw [hdirs, ← henc]; dsimp only [hndlInputs]; rw [pqInitInputs_files_eq]
        exact filesOf_append_of_regular hreg_dir
          ((regularFileList_bundle_files (publicBundleOf hndlBundleB)).append (regularFileList_coins hndlTape.toList)) p,
      fun f hf => ⟨(hreg_all f hf).1, (hreg_all f hf).2.1, ?_⟩⟩
    dsimp only [hndlInputs] at hf; rw [pqInitInputs_files_eq, henc] at hf
    have ⟨hl, hsz⟩ : (Arm64.hasLeadingSlash f.1 || Arm64.hasDotDot f.1) = false ∧ f.2.length < 2 ^ 31 := by
      rcases List.mem_append.mp hf with hfe | hfx
      · refine ⟨?_, commonFiles_alice_bounded hEq hwf f hfe⟩
        have hp := List.mem_map_of_mem (f := Prod.fst) hfe
        generalize f.1 = p at hp ⊢; clear f hf hfe; dsimp only [commonFiles, hndlRecords, List.map] at hp; revert p hp; decide
      · rcases List.mem_append.mp hfx with hfb | hfc
        · refine ⟨?_, (bundleFilesFlat_publicBundleOf hndlBundleB f hfb).2⟩
          have hp := List.mem_map_of_mem (f := Prod.fst) hfb
          generalize f.1 = p at hp ⊢; clear f hf hfx hfb
          cases hopk : hndlBundleB.opk <;>
            simp only [CryptoVerification.SignalSession.PublicBundle.files, publicBundleOf, hopk,
              Option.map, List.map_append, List.map_cons, List.map_nil] at hp <;> revert p hp <;> decide
        · rw [List.mem_singleton] at hfc; subst hfc
          exact ⟨by decide, by dsimp only; rw [List.Vector.toList_length]; decide⟩
    rw [Bool.or_eq_false_iff] at hl; exact ⟨hl.1, hl.2, Nat.le_trans (Nat.le_of_lt hsz) (by decide)⟩
  obtain ⟨st1, hst1⟩ := hndl_pqInitModel_ok
  let files := filesOf (hndlInputs.files ++ encodeDir hndlP st1)
  have hobs : pqxdhExpectedOutcome hndlP hndlInputs (pqInitModel nvX hndlP hndlStA0 hndlBundleB hndlTape) = .exited 0 [] files := by
    rw [hst1]; rfl
  have hpost := sdet (fun _ => nvX) (fun _ => hndlP) hndlInterp hndlInputs (.exited 0 [] files)
    ⟨hndlStA0, hndlInputs, wfPq_aliceInitPqParty hndlP_modelAgree hEq hwf, InputsEquiv.refl hndlInputs,
      .inl ⟨hndlBundleB, hndlTape, rfl, rfl, hobs.symm⟩⟩
  exact CliTraces.step (leaks := []) (fun _ h => nomatch h) hnext hinp (.inr ⟨_, rfl, hpost⟩)
    (CliTraces.breakInvert trivial (CliTraces.breakInvert trivial (CliTraces.done _)))

/-! ## Symbolic Model Explanation (`Explains`, `BrokenDH`, `AliceDone`, `HNDLPremise`) -/

private def hndlBh : BundleHandles := { spk := 14, spkSig := 15, pqpk := 20, pqpkSig := 21, opk := none }
private def hndlStepInit : Step := .aliceStart hndlRecords.alice hndlRecords.bob 4 6 hndlBh
private def hndlSteps : List Step := [hndlStepInit, .breakDH, .invertDH 2]
private def hndlAliceOut : AliceHandshakeOut :=
  Symbolic.Swarm.CREF.iniAliceOut (setupTrace hndlRecords) (randTerm 0 32) (DY.DiffieHellman.dhPk (randTerm 5 32))
    (DY.DiffieHellman.dhPk (randTerm 10 32)) (DY.PQKem.kemPk (randTerm 16 64)) none
private def hndlTr1 : ExecTrace := iniAliceStartTr (setupTrace hndlRecords) hndlRecords.alice hndlRecords.bob hndlAliceOut
private def hndlTr2 : ExecTrace := hndlTr1.append (⟨PQXDHEvent.BrokenDH⟩ : DY.ProtocolEvent.ExecEntryT PQXDHEvent)
private def hndlTr3 : ExecTrace := hndlTr2.append (⟨randTerm 0 32⟩ : DY.Network.ExecEntryT)
private def hndlInpVis : VisEntry :=
  ⟨.recv, [setupPublic hndlRecords 4, setupPublic hndlRecords 5, setupPublic hndlRecords 6, setupPublic hndlRecords 7], .bundle, none⟩
private def hndlDrsVis : List VisEntry :=
  rngEntry (randTerm 22 32) :: kyberCoinEntries (randTerm 23 32) ++ [{ rngEntry (randTerm 24 32) with anchor := some 27 }]
private def hndlLeakVis : VisEntry := ⟨.leak, [randTerm 0 32], .leakRecord, none⟩
private def hndlVis : List VisEntry := (hndlInpVis :: hndlDrsVis) ++ [hndlLeakVis]

private theorem stepIn_next (c : DY.ReachabilityConfig) [i : DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) : ((reachability.step (stepIn c x)).2.run tr).2.val = ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (i.pf_step x).symm

private theorem stepIn_isSome (c : DY.ReachabilityConfig) [i : DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) : ((reachability.step (stepIn c x)).2.run tr).1.isSome = ((c.step x).2.run tr).1.isSome :=
  congrArg (fun s => ((s.2.run tr).1).isSome) (i.pf_step x).symm

private theorem view_variant_dhPk (sk : DY.Bytes) : (DY.DiffieHellman.dhPk sk).view? DY.X25519.Variant.SubF = none := by
  simp only [DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk]
  exact DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)

private theorem hndl_tr0_eq : setupTrace hndlRecords = setupTr4 "alice" "bob" := by
  rw [Symbolic.Swarm.CREF.TR.setupTrace_eq hndlRecords hndlRecords_ne]; rfl

private theorem hndl_tr0_len : (setupTrace hndlRecords).length = 22 := by
  rw [hndl_tr0_eq]; simp [setupTr4, setupTr3, setupTr2, setupTr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2, DY.Trace.length_eq_1]

private theorem hndl_tr0_at2 :
    ((setupTrace hndlRecords).at? 2 : Option DY.Network.ExecEntryT) = some ⟨DY.DiffieHellman.dhPk (randTerm 0 32)⟩ := by
  rw [hndl_tr0_eq]; dsimp only [setupTr4, setupTr3, setupTr2, setupTr1]
  iterate 19 refine at?_le_some (DY.Trace.append_le _ _) ?_
  simpa [DY.Trace.append_eq_1, DY.Trace.length_eq_2, DY.Trace.length_eq_1] using DY.Trace.at?_append
    (((DY.Trace.nil : ExecTrace).append (Symbolic.Swarm.COMPOSED.CompTrace.RndE 32)).append
      (Symbolic.Swarm.COMPOSED.CompTrace.PQEvE
        (.IdentityRegistered "alice" (DY.DiffieHellman.dhPk (randTerm 0 32)) (DY.Signature.vk (randTerm 0 32)) true)))
    (⟨DY.DiffieHellman.dhPk (randTerm 0 32)⟩ : DY.Network.ExecEntryT)

private theorem hndl_le01 : setupTrace hndlRecords ≤ hndlTr1 := by
  dsimp only [hndlTr1, iniAliceStartTr]
  iterate 9 refine DY.Trace.le_trans _ _ _ ?_ (DY.Trace.append_le _ _)
  exact DY.Trace.le_refl _

private theorem hndlStepInit_exec : hndlStepInit.ok (setupTrace hndlRecords) = true ∧
    hndlStepInit.next (setupTrace hndlRecords) = hndlTr1 ∧
    stepView hndlStepInit (setupTrace hndlRecords) (runWrapped hndlInitEv) = hndlInpVis :: hndlDrsVis := by
  have h14 := Symbolic.Swarm.CREF.setupTrace_at?_14 hndlRecords hndlRecords_ne; rw [Symbolic.Swarm.CREF.setupPublic_4 hndlRecords hndlRecords_ne] at h14
  have h15 := Symbolic.Swarm.CREF.setupTrace_at?_15 hndlRecords hndlRecords_ne; rw [Symbolic.Swarm.CREF.setupPublic_5 hndlRecords hndlRecords_ne] at h15
  have h20 := Symbolic.Swarm.CREF.setupTrace_at?_20 hndlRecords hndlRecords_ne; rw [Symbolic.Swarm.CREF.setupPublic_6 hndlRecords hndlRecords_ne] at h20
  have h21 := Symbolic.Swarm.CREF.setupTrace_at?_21 hndlRecords hndlRecords_ne; rw [Symbolic.Swarm.CREF.setupPublic_7 hndlRecords hndlRecords_ne] at h21
  have hlow : DY.Libsignal.TripleRatchet.x25519LowOrder (DY.DiffieHellman.dhPk (randTerm 10 32)) = false := by
    have hv_lit : (DY.DiffieHellman.dhPk (randTerm 10 32)).view? DY.Literal.Literal.SubF = none := by
      simp only [DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk]
      exact DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF ({ sk := randTerm 10 32 } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
    simp only [DY.Libsignal.TripleRatchet.x25519LowOrder, DY.X25519.normalizeX25519Key,
      view_variant_dhPk, DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral, hv_lit]
  have hruns := Symbolic.Swarm.CREF.Runs.aliceStart (h := hndlBh)
    (Symbolic.Swarm.CREF.setupTrace_at?_4 hndlRecords hndlRecords_ne)
    (Symbolic.Swarm.CREF.setupTrace_at?_6 hndlRecords hndlRecords_ne)
    h14 h15 h20 h21 (DY.Signature.verify_sign _ _ _) (DY.Signature.verify_sign _ _ _) (hopk := trivial) (opk := none) hlow rfl
  have hok : hndlStepInit.ok (setupTrace hndlRecords) = true := (stepIn_isSome _ _ _).trans (congrArg Option.isSome hruns.1)
  have hnext : hndlStepInit.next (setupTrace hndlRecords) = hndlTr1 := (stepIn_next _ _ _).trans hruns.2
  refine ⟨hok, hnext, ?_⟩
  unfold stepView; simp only [hok, ↓reduceIte]; rw [hnext]
  have hrecv : received (setupTrace hndlRecords) [14, 15, 20, 21] =
      [setupPublic hndlRecords 4, setupPublic hndlRecords 5, setupPublic hndlRecords 6, setupPublic hndlRecords 7] :=
    Symbolic.Swarm.CREF.received_setupHandles hndlRecords [] hndlRecords_ne
  dsimp only [hndlStepInit, hndlBh, Option.toList, List.append_nil, hndlTr1]
  rw [Symbolic.Swarm.CREF.exposures_iniAliceStartTr, List.append_nil]; unfold aliceVis; dsimp only [Option.toList]
  rw [List.append_nil, hrecv,
    Symbolic.Swarm.CREF.newRandoms_iniAliceStartTr, Symbolic.Swarm.CREF.eventIdx_isAliceDone_iniAliceStartTr, hndl_tr0_len]; rfl

private theorem hndlBreakDH_next : Step.breakDH.next hndlTr1 = hndlTr2 :=
  (stepIn_next _ _ _).trans (Symbolic.Swarm.CREF.TR.Runs.logEvent hndlTr1 .BrokenDH).2

private theorem hndlInvertDH_exec : (Step.invertDH 2).ok hndlTr2 = true ∧ (Step.invertDH 2).next hndlTr2 = hndlTr3 ∧
    invertEntry (.invertDH 2) hndlTr2 .leakRecord = [hndlLeakVis] := by
  have hbrk : brokenDHB hndlTr2 = true := by
    unfold brokenDHB; rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, List.any_eq_true]
    refine ⟨hndlTr1.length, List.mem_range.mpr (by simp [hndlTr2, DY.Trace.append_eq_1, DY.Trace.length_eq_2]), ?_⟩
    dsimp only [hndlTr2]
    rw [Symbolic.Swarm.CREF.TR.at?_append_self hndlTr1 (⟨PQXDHEvent.BrokenDH⟩ : DY.ProtocolEvent.ExecEntryT PQXDHEvent)]
  have hat2 : (hndlTr2.at? 2 : Option DY.Network.ExecEntryT) = some ⟨DY.DiffieHellman.dhPk (randTerm 0 32)⟩ :=
    at?_le_some (DY.Trace.le_trans _ _ _ hndl_le01 (DY.Trace.append_le _ _)) hndl_tr0_at2
  have hdhSk : ∀ sk, DY.Libsignal.PQXDH.extractDhSecretKey (DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk sk)) = some sk :=
    fun sk => by unfold DY.X25519.normalizeX25519Key; rw [view_variant_dhPk]
                 simp only [DY.Libsignal.PQXDH.extractDhSecretKey, DY.DiffieHellman.dhPk, DY.DiffieHellman.CanDH.dhPk, DY.BytesView.view_pack]
  have hruns : Symbolic.Swarm.CREF.TR.Runs (DY.Libsignal.PQXDH.invertDH 2) hndlTr2 hndlTr2.length hndlTr3 := by
    unfold DY.Libsignal.PQXDH.invertDH; simp only [DY.Network.receiveMessage_eq_1]
    refine Symbolic.Swarm.CREF.TR.Runs.bind (Symbolic.Swarm.CREF.TR.Runs.requireTracePredicate hbrk)
      (Symbolic.Swarm.CREF.TR.Runs.bind (Symbolic.Swarm.CREF.TR.Runs.bind
        (Symbolic.Swarm.CREF.TR.Runs.getEntry hat2) (Symbolic.Swarm.CREF.TR.Runs.pure _ _)) ?_)
    rw [hdhSk]; exact Symbolic.Swarm.CREF.TR.Runs.sendMessage _ _
  have hok : (Step.invertDH 2).ok hndlTr2 = true := (stepIn_isSome _ _ _).trans (congrArg Option.isSome hruns.1)
  have hnext : (Step.invertDH 2).next hndlTr2 = hndlTr3 := (stepIn_next _ _ _).trans hruns.2
  refine ⟨hok, hnext, ?_⟩
  unfold invertEntry lastSent; rw [hnext]
  have hlen3 : hndlTr3.length = hndlTr2.length + 1 := by simp [hndlTr3, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  simp only [show hndlTr2.length < hndlTr3.length by omega, ↓reduceIte, show hndlTr3.length - 1 = hndlTr2.length by omega]
  dsimp only [hndlTr3]
  rw [Symbolic.Swarm.CREF.getMessageSentAt_of_at? (Symbolic.Swarm.CREF.TR.at?_append_self hndlTr2 _)]; rfl

private theorem hndl_explains : Explains hndlInterp hndlRecords hndlSem hndlGhost hndlSteps hndlVis hndlEvs := by
  have hrm : RunMatches hndlInterp hndlRecords hndlSem hndlGhost (setupTrace hndlRecords) hndlStepInit hndlInitEv (hndlInpVis :: hndlDrsVis) := by
    obtain ⟨hok, _, hview⟩ := hndlStepInit_exec
    refine ⟨rfl, rfl, by simp [hndlStepInit, hndlInitEv, runEventOf, hndlCall, Step.FitsCmd],
      by simp [hndlStepInit, Step.MatchesSetupPeer], hok, ⟨[], rfl⟩, hview.symm, hndlInpVis, hndlDrsVis, [],
      congrArg (hndlInpVis :: ·) (List.append_nil hndlDrsVis).symm, ?_, ?_, rfl, trivial, fun _ _ => trivial⟩
    · have hinp : hndlInitEv.input = bundleBlob (publicBundleOf hndlBundleB) := by
        dsimp only [hndlInitEv, runEventOf, runInput, hndlCall]; rw [parseBundleFiles_publicBundleOf]; rfl
      have hb4 : (bundleBlob (publicBundleOf hndlBundleB))[4]? = some 0#8 := by
        dsimp only [bundleBlob, publicBundleOf]
        rw [show hndlBundleB.opk = none from rfl, show hndlBundleB.regId = 20#32 from rfl]
        dsimp only [Option.map]; simp only [List.append_assoc]
        rw [List.getElem?_append_right (by simp [le32]), List.getElem?_append_left (by simp [le32])]; simp [le32]
      refine ⟨rfl, hinp ▸ Symbolic.Swarm.CREF.bundleCore_of_honestBundle hndlInterp hndlRecords hndlRecords_ne
          hndlSem hndlGhost hndlCompat _ hndlBundleB_honest (bundleBlob_publicBundleOf_length hndlBundleB), hinp ▸ hb4⟩
    · let ds := initiateDrawsOfCoins hndlTape.toList
      have hcoins : hndlTape.toList.length = initiateTapeLen := hndlTape.2
      have hflat : ds.flatten = hndlInitEv.coins := initiateDrawsOfCoins_flatten hcoins
      have hfor := Symbolic.Swarm.CREF.ini_forall₂_initiate_rng_34 hndlInterp hndlRecords hndlSem hndlGhost 22 ds
        (initiateDrawsOfCoins_lengths hcoins) (by rw [initiateDrawsOfCoins_getD_0]; rfl)
        (by rw [entropyBytes_initiateDrawsOfCoins]; rfl) (by rw [initiateDrawsOfCoins_getD_33]; rfl)
      rw [List.forall₂_map_left_iff] at hfor
      have hlay : ∀ v ∈ hndlDrsVis, v.layout ≠ .preKeySend ∧ ∀ eks, v.layout ≠ .preKeyInner eks := fun v hv => by
        dsimp only [hndlDrsVis, rngEntry, kyberCoinEntries] at hv
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | ⟨_, _, rfl⟩ | rfl <;> exact ⟨nofun, fun _ => nofun⟩
      refine ⟨ds, initiateDrawsOfCoins_nonempty hcoins, ⟨[], by rw [List.append_nil, hflat]⟩, ?_⟩
      change List.Forall₂ _ ds hndlDrsVis at hfor; rw [List.forall₂_iff_get] at hfor ⊢
      refine ⟨hfor.1, fun i hi₁ hi₂ => ?_⟩
      obtain ⟨hk, hl⟩ := hfor.2 i hi₁ hi₂; obtain ⟨hpks, hpki⟩ := hlay _ (List.get_mem hndlDrsVis ⟨i, hi₂⟩)
      refine ⟨hk, ?_⟩; dsimp only [DY.Libsignal.Composed.Refinement.eventBytes] at hl ⊢
      cases hv : (hndlDrsVis.get ⟨i, hi₂⟩).layout <;> simp only [hv] at hl ⊢
      all_goals first | exact hl | exact absurd hv hpks | exact absurd hv (hpki _)
  have hgwf : GhostWF hndlGhost hndlVis :=
    ⟨fun _ _ _ ts n hn _ => hndlFresh_length ts n hn, fun _ => .inl rfl, fun v hv hsend => by
      dsimp only [hndlVis, hndlInpVis, hndlDrsVis, hndlLeakVis, rngEntry, kyberCoinEntries] at hv
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | (⟨_, _, rfl⟩ | rfl) | rfl <;> nomatch hsend⟩
  have hsf : StepsStateFaithful hndlRecords hndlSteps := fun _ _ si _ _ _ _ _ hi _ hload _ _ => by
    have hmem := List.mem_of_getElem? hi; simp only [hndlSteps, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> cases hload
  let ids1 := nextBundleIds none hndlInitEv
  obtain ⟨hok, hnext, hentry⟩ := hndlInvertDH_exec
  have hγ0 : gamma hndlInterp hndlSem hndlGhost (randTerm 0 32) = hndlSkA := by
    rw [← Symbolic.Swarm.CREF.setupSecret_0 hndlRecords hndlRecords_ne]
    exact (Symbolic.Swarm.CREF.gamma_setupSecret hndlInterp hndlRecords hndlRecords_ne hndlSem hndlGhost hndlCompat).1
  have hγ_pk : gamma hndlInterp hndlSem hndlGhost (DY.DiffieHellman.dhPk (randTerm 0 32)) = hndlPkA := by
    rw [Symbolic.Swarm.CREF.ini_gamma_dhPk, hγ0]; rfl
  have hat2 : (hndlTr2.at? 2 : Option DY.Network.ExecEntryT) = some ⟨DY.DiffieHellman.dhPk (randTerm 0 32)⟩ :=
    at?_le_some (DY.Trace.le_trans _ _ _ hndl_le01 (DY.Trace.append_le _ _)) hndl_tr0_at2
  have hmsg2 := Symbolic.Swarm.CREF.getMessageSentAt_of_at? hat2
  have henv1 : EnvMatches hndlInterp hndlRecords hndlSem hndlGhost hndlTr1 .breakDH .breakDH [] := ⟨rfl, rfl⟩
  have henv2 : EnvMatches hndlInterp hndlRecords hndlSem hndlGhost hndlTr2
      (.invertDH 2) (.invertDH hndlPkA hndlSkA) [hndlLeakVis] :=
    ⟨2, rfl, hok, by rw [hmsg2]; exact congrArg some hγ_pk, hentry.symm,
      hndlLeakVis, rfl, rfl, randTerm 0 32, rfl, .inl hγ0.symm⟩
  exact ⟨hndlCompat, hgwf, ⟨Symbolic.Swarm.CREF.TR.setupRandoms_length hndlRecords hndlRecords_ne,
      Symbolic.Swarm.CREF.TR.setupTrace_reachable hndlRecords, ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, hsf⟩,
    MatchesEventsAt.run1 (pre := []) (fun _ h => nomatch h) hrm
      (by change MatchesEventsAt _ _ _ _ ids1 (hndlStepInit.next (setupTrace hndlRecords)) _ _ _; rw [hndlStepInit_exec.2.1]
          exact MatchesEventsAt.env (pre := []) (fun _ h => nomatch h) henv1
            (by change MatchesEventsAt _ _ _ _ ids1 (Step.breakDH.next hndlTr1) _ _ _; rw [hndlBreakDH_next]
                exact MatchesEventsAt.env (pre := []) (fun _ h => nomatch h) henv2
                  (by change MatchesEventsAt _ _ _ _ ids1 ((Step.invertDH 2).next hndlTr2) _ _ _; rw [hnext]
                      exact MatchesEventsAt.nil (fun _ h => nomatch h))))⟩

private def isSetupOrAliceDone : PQXDHEvent → Bool
  | .IdentityRegistered .. | .SignedPrekeyPublished .. | .PQPrekeyPublished ..
  | .OneTimePrekeyPublished .. | .AliceDone .. => true | _ => false

/-- There exist an extern interpretation, model parameters, well-formed setup records, and a
guarded CLI trace with an `invertDH` event whose `Explains` witness completes a handshake
(`AliceDone` at `i`), logs `BrokenDH`, and satisfies `HNDLPremise` for that session. -/
theorem cli_hndl_witness : ∃ (interp : ExternInterpretation) (P : PEParams) (r : ProtocolSetup) (evs : List CliEvent)
      (S : OpaqueSymbolSemantics) (g : Ghost) (ss : List Step) (vis : List VisEntry),
      ExternContractsHoldCli interp ∧ ModelAgree interp P ∧ ProtocolSetupWF r ∧
      CliTraces (PqModelRel interp P) interp r (CliTurn.init (initDirs interp r)) evs ∧
      InvertsGuarded interp r evs ∧
      (∃ pk sk, CliEvent.env (EnvEvent.invertDH pk sk) ∈ evs) ∧
      Explains interp r S g ss vis evs ∧
      (runTrace r ss).EventLogged PQXDHEvent.BrokenDH ∧
      ∃ a b ikA ikB spk pqpk opk ek ct keys i,
        (runTrace r ss).EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) i ∧
        HNDLPremise a b ikA ikB spk pqpk i (runTrace r ss) := by
  have hrun : runTrace hndlRecords hndlSteps = hndlTr3 := by
    dsimp only [runTrace, hndlSteps, runSteps]; rw [hndlStepInit_exec.2.1, hndlBreakDH_next, hndlInvertDH_exec.2.1]
  have hnil : ∀ ev, (DY.Trace.nil : ExecTrace).EventLogged ev → isSetupOrAliceDone ev = true := fun _ ⟨_, h⟩ => by
    simp only [DY.Trace.EventLoggedAt_eq_1, DY.Trace.at?, DY.Trace.nil_length_not_lt, ↓reduceDIte, reduceCtorEq] at h
  have hoth : ∀ {E : Type} [DY.ExecTraceTypes.Has E] {tr : ExecTrace} {e : E},
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none →
      (∀ ev, tr.EventLogged ev → isSetupOrAliceDone ev = true) →
      ∀ ev, (tr.append e).EventLogged ev → isSetupOrAliceDone ev = true := fun hn ih ev h => ih ev ((eventLogged_append_other_iff hn).mp h)
  have hpq : ∀ {tr : ExecTrace} {ev₀ : PQXDHEvent}, isSetupOrAliceDone ev₀ = true →
      (∀ ev, tr.EventLogged ev → isSetupOrAliceDone ev = true) →
      ∀ ev, (tr.append (⟨ev₀⟩ : DY.ProtocolEvent.ExecEntryT PQXDHEvent)).EventLogged ev → isSetupOrAliceDone ev = true :=
    fun hok ih ev h => (eventLogged_append_same_iff.mp h).elim (ih ev) (· ▸ hok)
  have htr1 : ∀ ev, hndlTr1.EventLogged ev → isSetupOrAliceDone ev = true := by
    have h0 : ∀ ev, (setupTrace hndlRecords).EventLogged ev → isSetupOrAliceDone ev = true := by
      rw [hndl_tr0_eq]; unfold setupTr4 setupTr3 setupTr2 setupTr1
      exact hoth rfl (hoth rfl (hoth rfl (hpq rfl (hoth rfl (hoth rfl (hoth rfl (hoth rfl (hoth rfl (hpq rfl
        (hoth rfl (hoth rfl (hoth rfl (hoth rfl (hoth rfl (hpq rfl (hoth rfl (hoth rfl (hoth rfl (hoth rfl
        (hpq rfl (hoth rfl hnil)))))))))))))))))))))
    dsimp only [hndlTr1, iniAliceStartTr]
    exact hoth rfl (hoth rfl (hoth rfl (hpq rfl (hoth rfl (hoth rfl (hoth rfl (hoth rfl (hoth rfl h0))))))))
  have hno : ∀ {ev : PQXDHEvent}, isSetupOrAliceDone ev = false → PQXDHEvent.BrokenDH ≠ ev → ¬ hndlTr3.EventLogged ev := by
    intro ev h1 h2 h
    dsimp only [hndlTr3, hndlTr2] at h
    exact (eventLogged_append_same_iff.mp ((eventLogged_append_other_iff rfl).mp h)).elim
      (fun h' => by have := htr1 _ h'; rw [h1] at this; cases this) h2
  have hinv : InvertsGuarded hndlInterp hndlRecords hndlEvs := fun pre post e heq => by
    dsimp only [hndlEvs] at heq
    rcases pre with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, pre'⟩⟩⟩
    · simp at heq
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.env.injEq] at heq
      obtain ⟨_, rfl, _⟩ := heq; trivial
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.env.injEq] at heq
      obtain ⟨rfl, rfl, rfl, _⟩ := heq
      exact ⟨.tail _ (.head _), .inl (.inl rfl), rfl⟩
    · simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨_, _, _, hnil'⟩ := heq; nomatch (List.append_eq_nil_iff.mp hnil'.symm).2
  have hap : (runTrace hndlRecords hndlSteps).EventLoggedAt
      (PQXDHEvent.AliceDone hndlRecords.alice hndlRecords.bob hndlAliceOut.ikA hndlAliceOut.ikB
        hndlAliceOut.spk hndlAliceOut.pqpk hndlAliceOut.opk hndlAliceOut.ek
        hndlAliceOut.ct hndlAliceOut.keys) 27 ∧
      HNDLPremise hndlRecords.alice hndlRecords.bob hndlAliceOut.ikA hndlAliceOut.ikB
        hndlAliceOut.spk hndlAliceOut.pqpk 27 (runTrace hndlRecords hndlSteps) := by
    rw [hrun]
    refine ⟨?_, ?_, hno rfl (fun h => nomatch h), hno rfl (fun h => nomatch h),
      hno rfl (fun h => nomatch h), hno rfl (fun h => nomatch h), hno rfl (fun h => nomatch h)⟩
    · have hget := (Symbolic.Swarm.CREF.getEventAt_pq_iniAliceStartTr
        (setupTrace hndlRecords) hndlRecords.alice hndlRecords.bob hndlAliceOut).2.2.2.2.2.1
      rw [hndl_tr0_len, ← DY.Trace.EventLoggedAt_eq_getEventAt] at hget
      exact eventLoggedAt_mono (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)) hget
    · intro j hj
      rcases eventLoggedAt_append_same (eventLoggedAt_append_other rfl hj) with ⟨_, hj1⟩ | ⟨rfl, _⟩
      · exact absurd (htr1 PQXDHEvent.BrokenDH ⟨j, hj1⟩) (by decide)
      · have hlen1 : hndlTr1.length = 31 := by dsimp only [hndlTr1]; rw [Symbolic.Swarm.CREF.length_iniAliceStartTr, hndl_tr0_len]
        omega
  exact ⟨hndlInterp, hndlP, hndlRecords, hndlEvs, hndlSem, hndlGhost, hndlSteps, hndlVis,
    cliWitnessInterp_contracts, hndlP_modelAgree, hndlRecords_wf, hndl_cliTraces, hinv,
    ⟨hndlPkA, hndlSkA, .tail _ (.tail _ (.head _))⟩, hndl_explains,
    hrun ▸ eventLogged_mono (DY.Trace.append_le _ _) (eventLogged_here hndlTr1 PQXDHEvent.BrokenDH),
    _, _, _, _, _, _, _, _, _, _, 27, hap⟩

end Symbolic.Proofs.Tests.Model.ExplanationTightness.CliHndlWitness
