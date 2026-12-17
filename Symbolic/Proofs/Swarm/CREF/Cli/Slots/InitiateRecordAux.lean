/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateDefs
import LibsignalBinary.UntrustedSpecs.SignalSession.PqSession
import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge
import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoAPure
import Symbolic.Proofs.Swarm.CREF.Prelude

/-!
# CLI `init` Crypto, SPQR Initialization, and Record Length Helpers

Relates `P.C` under `ModelAgree` to `cryptoOf'`, proves SPQR V1 `.init .a2b`
byte agreement, and bounds `encodeRecordUnderExtras` to preserve
`PqxdhPartyInSpecDomain` after `initiateState`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.Cli.Slots
open Symbolic.Swarm.CREF.CliPure

open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure
cref_open
open Symbolic.Swarm.CREF.CliPure

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E
open CryptoVerification.SignalSession
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.RngG.CliPure.DecCrypto (keyToBytes32_bytesToKey32_of_length_eq_32)

/-! ## `ModelAgree` crypto and key-pair generation bridges -/

theorem crypto_eq_cryptoOf'_of_modelAgree {interp : ExternInterpretation} {P : PEParams}
    (hagree : ModelAgree interp P) :
    P.C = cryptoOf' interp P.C.E P.C.D :=
  Symbolic.Swarm.CREF.Cli.crypto_eq_cryptoOf'_of_modelAgree hagree

theorem keyPair_generate_bytesToKey32_eq_keyPairOf (C : Crypto) {bs : HwBytes} (hbs : bs.length = 32) :
    KeyPair.generate C (HKDF.bytesToKey32 bs) = keyPairOf C (vec32 bs) := by
  have hveq : Ratchet.keyToBytesVec32 (HKDF.bytesToKey32 bs) = vec32 bs := by
    apply List.Vector.eq
    change HMAC.keyToBytes32 (HKDF.bytesToKey32 bs) = (vec32 bs).toList
    rw [keyToBytes32_bytesToKey32_of_length_eq_32 bs hbs,
      Proofs.libsignal.Hooks2.vec32_toList_of_length_32' bs hbs]
  unfold KeyPair.generate keyPairOf; rw [hveq]

theorem keyPairOf_vec32_priv_pub {interp : ExternInterpretation} {P : PEParams}
    (hagree : ModelAgree interp P) {bs : HwBytes} (hbs : bs.length = 32) :
    (keyPairOf P.C (vec32 bs)).privateKey.bytes.toList = clamp bs ∧
    (keyPairOf P.C (vec32 bs)).publicKey.bytes.toList = pubBytes interp bs := by
  have hvec : (vec32 bs).toList = bs := Proofs.libsignal.Hooks2.vec32_toList_of_length_32' bs hbs
  refine ⟨by rw [keyPairOf, clampScalar_toList_eq_composedClamp, hvec], ?_⟩
  conv_rhs => rw [← hvec]
  exact (Symbolic.Swarm.CREF.Cli.pubBytes_eq_keyPairOf_of_modelAgree hagree (vec32 bs)).symm

/-! ## SPQR V1 `.init .a2b` bridge -/

theorem spqrPq_init_a2b_eq_compSemOf {interp : ExternInterpretation} {P : PEParams}
    (hagree : ModelAgree interp P) (r : ProtocolSetup) {pqr0 : HwBytes} (hpqr : pqr0.length = 32) :
    (pqxdhSpqrSession P).init .a2b (HKDF.bytesToKey32 pqr0) = (compSemOf interp r).init pqr0 [0#8] := by
  unfold pqxdhSpqrSession CryptoVerification.LibsignalSpqrV1.spqrV1Session
    CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith
    CryptoVerification.LibsignalSpqrV1.spqrV1Init
    CryptoVerification.LibsignalSpqrV1.spqrV1InitialStateFor
    CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams
  dsimp only
  rw [hagree.1, keyToBytes32_bytesToKey32_of_length_eq_32 pqr0 hpqr]
  rfl

/-! ## Record length bound and `PqxdhPartyInSpecDomain` preservation -/

theorem encodeRecordX_initiateState_lt_2pow31 {X : UnreachedPqxdhPrimitives} {P : PEParams}
    {pty : Party} {me : LocalIdentity} {bE : PreKeyBundleFields}
    {tVec : List.Vector (BitVec 8) initiateTapeLen}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hinit : initiateState X P pty me bE tVec = some (x, g)) :
    (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31 := by
  have hcap := LibsignalBinary.UntrustedSpecs.SignalSession.reachPq_encodeRecordX_length_le_fileCapBytes
    (ReachablePqxdhSession.initiate X pty me bE tVec x g hinit)
  unfold fileCapBytes at hcap; omega

theorem wfPq_after_initiateState {interp : ExternInterpretation} {P : PEParams}
    (hagree : ModelAgree interp P) (hEq : ExternCryptoLawsHold interp)
    {r : ProtocolSetup} (hwf : ProtocolSetupWF r)
    {st : PqParty} (hal : AlicePqParty interp r st) (hwf_st : PqxdhPartyInSpecDomain P st)
    {X : UnreachedPqxdhPrimitives} {bE : PreKeyBundleFields}
    {tVec : List.Vector (BitVec 8) initiateTapeLen}
    (htrust : st.trusts ⟨⟨bE.idPub⟩⟩ = true)
    {x : RecordExtras} {g : GhostState HwBytes}
    (hinit : initiateState X P st.party st.me bE tVec = some (x, g)) :
    let st' : PqParty := { st with peerId := some ⟨⟨bE.idPub⟩⟩, session := some (x, g) }
    AlicePqParty interp r st' ∧
    ReachablePqxdhSession P st'.me x g ∧
    g.party = st'.party ∧
    PqxdhPartyInSpecDomain P st' := by
  intro st'
  have hpeer_eq : (some ⟨⟨bE.idPub⟩⟩ : Option IdentityKey) = st.peerId := by
    unfold PqParty.trusts at htrust; rw [hal.peerId_eq] at htrust ⊢
    simp only [decide_eq_true_eq] at htrust; rw [htrust]
  have hal' : AlicePqParty interp r st' :=
    ⟨hal.party_eq, hal.me_eq, hpeer_eq.trans hal.peerId_eq, hal.signed_nil,
     hal.oneTime_nil, hal.kyberOneTime_nil, hal.kyberLastResort_nil⟩
  have hreach : ReachablePqxdhSession P st'.me x g :=
    ReachablePqxdhSession.initiate X st.party st.me bE tVec x g hinit
  have hg_party : g.party = st'.party := by
    unfold initiateState at hinit
    rcases hik : SignalPqxdh.Model.initiateKeys (modelPrims X P) (initiateInput P st.me bE tVec) with
      _ | ⟨dk, hdr⟩; · simp [hik] at hinit
    rw [hik] at hinit; dsimp only at hinit
    rcases hii : initializeInitiatorSession P.C (pqxdhSpqrSession P)
        ⟨(keyPairOf P.C st.me.idPriv).publicKey⟩ ⟨⟨bE.idPub⟩⟩ ⟨bE.spkPub⟩
        (HKDF.bytesToKey32 (ofU8 dk.rootKey)) (HKDF.bytesToKey32 (ofU8 dk.chainKey))
        (HKDF.bytesToKey32 (ofU8 dk.pqrKey))
        (HKDF.bytesToKey32 ((tVec.toList.drop 160).take 32)) with _ | sess
    · simp [hii] at hinit
    · rw [hii] at hinit; simp only [Option.some.injEq, Prod.mk.injEq] at hinit
      rcases hinit with ⟨_, rfl⟩; rfl
  have hrec_lt := encodeRecordX_initiateState_lt_2pow31 hinit
  refine ⟨hal', hreach, hg_party, ⟨fun x' g' hs' => ?_, ?_,
    hwf_st.2.2.1, hwf_st.2.2.2.1, hwf_st.2.2.2.2.1, hwf_st.2.2.2.2.2⟩⟩
  · dsimp only [st'] at hs'; simp only [Option.some.injEq, Prod.mk.injEq] at hs'
    rcases hs' with ⟨rfl, rfl⟩; exact ⟨⟨g, hreach, rfl, rfl⟩, hg_party, hrec_lt⟩
  · rw [encodeDir_of_alicePqParty hagree hEq hwf hal']; dsimp only [st']; intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact ⟨commonFiles_alice_bounded hEq hwf f hf, fun _ => commonFiles_alice_fileCapBytes hEq hwf f hf⟩
    · rw [List.mem_singleton] at hf; subst hf
      exact ⟨hrec_lt, fun _ =>
        LibsignalBinary.UntrustedSpecs.SignalSession.reachPq_encodeRecordX_length_le_fileCapBytes hreach⟩

end Symbolic.Swarm.CREF.Cli.Slots
