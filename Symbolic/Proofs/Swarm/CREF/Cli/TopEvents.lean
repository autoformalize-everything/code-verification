/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.Binary
public import Symbolic.Proofs.SpecLemmas.ElfBindingProofDefs
public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.LemmasPure
import Symbolic.Proofs.Swarm.UA.BreakInvert
import Symbolic.Proofs.Swarm.UA.HwKnows
import Symbolic.Proofs.TopLevelHelpers.Composed.FS
import Symbolic.Proofs.TopLevelHelpers.Composed.Handshake
import Symbolic.Proofs.TopLevelHelpers.Composed.PCS

/-!
# CLI Model Refinement and Security Preservation over CLI Events

Proves `comp_refinement_preservation_cli`, `all_model_security_queries_hold`,
`signalSessionSecureFor_of_refines`, and the CLI model refinement theorems
(`comp_refines_cli_model`, `comp_refines_cli_model_real`).
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement.Cli

open DY DY.Comparse
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Security (SignalSessionSecureForLegacy)
open CryptoVerification.SignalSession (Inputs Outcome realCrypto realPqxdhPrims)

open CryptoVerification.LibsignalSpqrV1 (spqrV1 spqrV1_eq)
open Symbolic.Swarm.CREF (compSemOf)
open Symbolic.Swarm.CREF.Cli (interpOfParams)
open Symbolic.Swarm.SHARED.HookAuth (spqrDepsWithMac_hmacFnOfSha spqrV1WithMac)
open Symbolic.Swarm.SHARED.SpqrBytes (spqrSendB)

theorem runSteps_reachable : ∀ (ss : List Step) (tr : ExecTrace),
    tr.Reachable reachability → StepsWF ss tr → (runSteps ss tr).Reachable reachability
  | [], _, h, _ => h
  | s :: ss, tr, h, ⟨hpre, _, hwf⟩ =>
    runSteps_reachable ss (s.next tr) (Trace.Reachable.Step s.toInput hpre h) hwf

theorem runTrace_reachable_of_explains {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs : List CliEvent}
    (h : Explains interp r S g ss vis evs) : (runTrace r ss).Reachable reachability :=
  runSteps_reachable ss (setupTrace r) h.2.2.1.2.1 h.2.2.1.2.2.1

/-- Hardware attacker knowledge under an explanation implies Dolev-Yao attacker knowledge on the
explained model trace. -/
theorem hwAttackerKnows_implies_attackerKnows_of_explains {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {evs : List CliEvent} (h : Explains interp r S g ss vis evs) {t : DY.Bytes}
    (ht : HwAttackerKnows r vis t) : t.AttackerKnows (runTrace r ss) :=
  Symbolic.Proofs.Swarm.UA.HwKnows.hwAttackerKnows_implies_attackerKnows_of_explains' h ht

private theorem trKeyKnown_mono {K₁ K₂ : DY.Bytes → Prop} (hk : ∀ t, K₁ t → K₂ t) {mk pqSalt : DY.Bytes}
    (h : TripleRatchet.Cheval.TRKeyKnown K₁ mk pqSalt) :
    TripleRatchet.Cheval.TRKeyKnown K₂ mk pqSalt :=
  h.imp (hk _) (hk _)

/-- Lifts `Security.AllModelSecurityQueriesHold` from reachable model traces to hardware CLI event
traces via `Explains`. -/
theorem asmSecure_of_model_theorems (hM : Security.AllModelSecurityQueriesHold)
    (interp : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (evs : List CliEvent) :
    AllSecurityQueriesHoldOnHwTrace interp r S evs := by
  rcases hM with ⟨hFS, hPCS, hRS, hIS, hAu, hPA, hHFS, hKCI, hSI, hHNDL⟩
  intro g ss vis hE
  have hreach : (runTrace r ss).Reachable reachability := runTrace_reachable_of_explains hE
  have hk : ∀ b, HwAttackerKnows r vis b → b.AttackerKnows (runTrace r ss) :=
    fun _ => hwAttackerKnows_implies_attackerKnows_of_explains hE
  exact ⟨ fun mk pqSalt hmk hkn => hFS _ hreach mk pqSalt hmk (trKeyKnown_mono hk hkn),
    fun mk pqSalt rk_prev ownSk peerSk hmk hkn hown hpeer hder =>
      hPCS _ hreach mk pqSalt rk_prev ownSk peerSk hmk (trKeyKnown_mono hk hkn) hown hpeer hder,
    fun a b ikA ikB spk pqpk opk ek ct keys i hd k hblk hkn =>
      hRS _ hreach a b ikA ikB spk pqpk opk ek ct keys i hd k hblk (hk _ hkn),
    fun b a ikB ikA spk pqpk opk ek ct keys i hd k hblk hkn =>
      hIS _ hreach b a ikB ikA spk pqpk opk ek ct keys i hd k hblk (hk _ hkn),
    hAu _ hreach, hPA _ hreach,
    fun a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp hkn =>
      hHFS _ hreach a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp (hk _ hkn),
    hKCI _ hreach,
    fun a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp hkn =>
      hSI _ hreach a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp (hk _ hkn),
    fun a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp hkn =>
      hHNDL _ hreach a b ikA ikB spk pqpk opk keys i hd hp k hblk hnexp (hk _ hkn)⟩

/-- Whole-protocol CLI model refinement over CLI events: every guarded CLI trace from provisioned
directories is explained by a model run (`Explains`) or satisfies `CollisionAfterExplainedPrefix`. -/
theorem comp_refines_cli_model : CompRefinesCliModel :=
  Symbolic.Proofs.Swarm.UA.BreakInvert.comp_refines_cli_model_ua_b

private theorem realSpqrMatch_compSemOf_real {interp : ExternInterpretation}
    (hmatch : RealPrimsMatch interp) (r : ProtocolSetup) :
    RealSpqrMatch (compSemOf (interpOfParams interp ⟨realCliHooks.C, realCliHooks.Q⟩) r) := by
  let P₀ : CryptoVerification.E2E.PEParams := ⟨realCliHooks.C, realCliHooks.Q⟩
  have hF' : DY.Libsignal.Refinement.sha256CompressFunction (interpOfParams interp P₀) = realCrypto.F := by
    rw [Symbolic.Swarm.CREF.Cli.sha256CompressFunction_interpOfParams]
    exact hmatch.1.symm
  have hK' : Symbolic.Swarm.SHARED.HookAuth.mlkemOf (interpOfParams interp P₀) = realPqxdhPrims.K :=
    Symbolic.Swarm.CREF.Cli.mlkemOf_interpOfParams interp P₀
  have hM' : Symbolic.Swarm.SHARED.HookAuth.hmacFnOf (interpOfParams interp P₀) =
      Symbolic.Swarm.SHARED.HookAuth.hmacFnOfSha realCrypto.F :=
    Symbolic.Swarm.CREF.Cli.hmacFnOf_interpOfParams interp P₀
  have hdir : ∀ p : HwBytes, Symbolic.Swarm.SHARED.SpqrBytes.spqrDirOfParams? p = spqrDirOfParams? p := fun p => by
    unfold Symbolic.Swarm.SHARED.SpqrBytes.spqrDirOfParams? spqrDirOfParams?
    by_cases hp0 : p = [0#8] <;> by_cases hp1 : p = [1#8] <;> simp [hp0, hp1]
  have hidx : ∀ b : HwBytes, Symbolic.Swarm.SHARED.SpqrBytes.spqrIdxOfBytes? b = spqrIdxOfBytes? b := fun b => by
    rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext k p
    dsimp only [compSemOf, Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf,
      Symbolic.Swarm.SHARED.SpqrBytes.spqrInitB, realSpqrInit]
    rw [hdir p, hF', hK', hM', spqrDepsWithMac_hmacFnOfSha]
    rcases spqrDirOfParams? p with _ | dir
    · rfl
    · dsimp only
      rcases CryptoVerification.LibsignalSpqrV1.initialState
          (CryptoVerification.LibsignalSpqrV1.spqrDeps realCrypto.F realPqxdhPrims.K)
          { direction := dir, version := .v1, minVersion := .v1, authKey := k,
            chainParams := CryptoVerification.LibsignalSpqrV1.DEFAULT_CHAIN_PARAMS } with
        _ | st <;> rfl
  · funext k p idxBytes
    dsimp only [compSemOf, Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyOf,
      Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyB, realSpqrChainKey]
    rw [hdir p, hidx idxBytes, hF']
    rcases spqrDirOfParams? p with _ | dir
    · rfl
    · rcases spqrIdxOfBytes? idxBytes with _ | idx
      · rfl
      · dsimp only
        rcases CryptoVerification.LibsignalSpqrV1.Chain.new
            (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith realCrypto.F) k dir.switch
            CryptoVerification.LibsignalSpqrV1.DEFAULT_CHAIN_PARAMS.intoPb with
          _ | chain0
        · rfl
        · dsimp only
          rcases chain0.recvKey (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith realCrypto.F) 0#64 idx with
            _ | ⟨_, key⟩ <;> rfl
  · funext st coins
    dsimp only [compSemOf, Symbolic.Swarm.SHARED.SpqrBytes.spqrSendStateOf,
      Symbolic.Swarm.SHARED.SpqrBytes.spqrSendStateB, spqrSendB,
      spqrV1WithMac, realSpqrSendState]
    rw [hF', hK', hM', spqrDepsWithMac_hmacFnOfSha, ← spqrV1_eq]
    rcases (spqrV1 realCrypto.F realPqxdhPrims.K).send st coins with
      _ | ⟨st', _ | v, msg⟩ <;> rfl
  · funext st coins
    dsimp only [compSemOf, Symbolic.Swarm.SHARED.SpqrBytes.spqrSendKeyOf,
      Symbolic.Swarm.SHARED.SpqrBytes.spqrSendKeyB, spqrSendB,
      spqrV1WithMac, realSpqrSendKey]
    rw [hF', hK', hM', spqrDepsWithMac_hmacFnOfSha, ← spqrV1_eq]
    rcases (spqrV1 realCrypto.F realPqxdhPrims.K).send st coins with
      _ | ⟨st', _ | v, msg⟩ <;> rfl
  · funext st coins
    dsimp only [compSemOf, Symbolic.Swarm.SHARED.SpqrBytes.spqrSendMsgOf,
      Symbolic.Swarm.SHARED.SpqrBytes.spqrSendMsgB, spqrSendB,
      spqrV1WithMac, realSpqrSendMsg]
    rw [hF', hK', hM', spqrDepsWithMac_hmacFnOfSha, ← spqrV1_eq]
    rcases (spqrV1 realCrypto.F realPqxdhPrims.K).send st coins with
      _ | ⟨st', _ | v, msg⟩ <;> rfl
  · funext st msg
    dsimp only [compSemOf, Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvStateOf,
      Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvStateB, Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvB,
      Symbolic.Swarm.SHARED.HookAuth.spqrV1RecvWithMac, realSpqrRecvState]
    rw [hF', hK', hM', spqrDepsWithMac_hmacFnOfSha, ← CryptoVerification.LibsignalSpqrV1.spqrV1Recv_eq]
    rcases (CryptoVerification.LibsignalSpqrV1.spqrV1Recv realCrypto.F realPqxdhPrims.K).recv st msg with
      _ | ⟨st', _ | k⟩ <;> rfl
  · funext st msg
    dsimp only [compSemOf, Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvKeyOf,
      Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvKeyB, Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvB,
      Symbolic.Swarm.SHARED.HookAuth.spqrV1RecvWithMac, realSpqrRecvKey]
    rw [hF', hK', hM', spqrDepsWithMac_hmacFnOfSha, ← CryptoVerification.LibsignalSpqrV1.spqrV1Recv_eq]
    rcases (CryptoVerification.LibsignalSpqrV1.spqrV1Recv realCrypto.F realPqxdhPrims.K).recv st msg with
      _ | ⟨st', _ | k⟩ <;> rfl

private theorem vk_compSemOf_real (interp : ExternInterpretation)
    (P : CryptoVerification.E2E.PEParams) (r : ProtocolSetup) :
    (compSemOf (interpOfParams interp P) r).vk = pubBytes interp := by
  funext sk
  dsimp only [compSemOf, pubBytes]
  rw [clamp_clamp, Symbolic.Swarm.CREF.Cli.interpOfParams_other interp P
    DY.Libsignal.Refinement.x25519PublicKeySymbol _ (by decide)]

/-- Whole-protocol CLI model refinement at `realCliHooks` with real SPQR V1 semantics and `vk`
pinned to `pubBytes interp` (`withRealSpqr`). -/
theorem comp_refines_cli_model_real : CompRefinesCliRealAt
      (fun interp => PqModelRel interp ⟨realCliHooks.C, realCliHooks.Q⟩) := by
  intro interp hext hmatch r hr
  have hagree : ModelAgree interp ⟨realCliHooks.C, realCliHooks.Q⟩ := hmatch
  exact (exists_withRealSpqr_iff interp (fun S =>
      ∀ evs : List CliEvent, CliTraces (PqModelRel interp ⟨realCliHooks.C, realCliHooks.Q⟩) interp r
          (CliTurn.init (initDirs interp r)) evs →
        InvertsGuarded interp r evs → (∃ g ss vis, Explains interp r S g ss vis evs) ∨
            CollisionAfterExplainedPrefix interp r S evs)).mpr
    ⟨compSemOf (interpOfParams interp ⟨realCliHooks.C, realCliHooks.Q⟩) r, realSpqrMatch_compSemOf_real hmatch r,
      vk_compSemOf_real interp ⟨realCliHooks.C, realCliHooks.Q⟩ r,
      Symbolic.Proofs.Swarm.UA.BreakInvert.comp_refines_cli_model_ua_b_at
        interp hext ⟨realCliHooks.C, realCliHooks.Q⟩ hagree r hr⟩

/-- Lifts `AllModelSecurityQueriesHold` across `CompRefinesCliForLegacy R` to `SignalSessionSecureForLegacy R`. -/
theorem comp_refinement_preservation_cli (R : Inputs → Option Outcome → Prop) :
    Security.AllModelSecurityQueriesHold → CompRefinesCliForLegacy R → SignalSessionSecureForLegacy R := by
  intro hM hR interp hext hmatch r hwf
  obtain ⟨T, hS⟩ := hR interp hext hmatch r hwf
  have hSec : ∀ evs', AllSecurityQueriesHoldOnHwTrace interp r (withRealSpqr interp T) evs' :=
    asmSecure_of_model_theorems hM interp r (withRealSpqr interp T)
  exact ⟨T, fun evs htr hg _hcf => (hS evs htr hg).imp (fun hE => ⟨hE, hSec evs⟩)
    (fun ⟨evs₁, ev, evs₂, g, ss, vis, heq, hE, hN⟩ =>
      ⟨evs₁, ev, evs₂, heq, ⟨g, ss, vis, hE, hN⟩, hSec evs₁⟩)⟩

/-- Conjunction of the ten composed model security theorems. -/
theorem all_model_security_queries_hold : Security.AllModelSecurityQueriesHold :=
  ⟨Symbolic.Proofs.TopLevelHelpers.Composed.FS.forward_secrecy,
   Symbolic.Proofs.TopLevelHelpers.Composed.PCS.post_compromise_security,
   Symbolic.Proofs.TopLevelHelpers.Composed.Handshake.alice_initiator_secrecy,
   Symbolic.Proofs.TopLevelHelpers.Composed.Handshake.bob_responder_secrecy,
   Symbolic.Proofs.TopLevelHelpers.Composed.Handshake.authentication,
   Symbolic.Proofs.TopLevelHelpers.Composed.Handshake.peer_authentication,
   Symbolic.Proofs.TopLevelHelpers.Composed.Handshake.handshake_forward_secrecy,
   Symbolic.Proofs.TopLevelHelpers.Composed.Handshake.kci_resistance,
   Symbolic.Proofs.TopLevelHelpers.Composed.Handshake.session_independence,
   Symbolic.Proofs.TopLevelHelpers.Composed.Handshake.hndl_resistance⟩

/-- `comp_refinement_preservation_cli` specialized to `all_model_security_queries_hold`. -/
theorem signalSessionSecureFor_of_refines
    {R : Inputs → Option Outcome → Prop} (hR : CompRefinesCliForLegacy R) : SignalSessionSecureForLegacy R :=
  comp_refinement_preservation_cli R all_model_security_queries_hold hR

end DY.Libsignal.Composed.Refinement.Cli
