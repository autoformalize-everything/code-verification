/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSimRuns
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import Symbolic.Specifications.Refinement.Concretization
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase

/-!
# Forward Projection of `ExplainsKeygen` to Legacy `Explains` (Block 1)

Proves `explainsKeygen_to_legacy` and `not_explainsKeygen_of_legacy` (100% black-box for all 31
bugs): any directory-opaque `ExplainsKeygen` explanation `(gN, ssN, visN)` of `evsKg` projects
lockstep onto a legacy `Explains` explanation
`(projGhost cfg, padNetSteps cfg ++ ssN.map (projStep cfg), visN.map (projVisEntry cfg))`
of `evs0` under `patchInterpForKeygen`, `compRecordsReal`, and `bridgeSem` (`RealSpqrMatch`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj

open scoped DY.Libsignal.Composed
open DY (ExecTrace ExecTraceTypes Participant ReachabilityConfig Trace Traceful)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Cmd Inputs Outcome)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent EnvEvent RunEvent)
open DY.Libsignal.PQXDH (BundleHandles PQXDHState PQXDHEvent encodeEC encodeKEM)
open DY.Libsignal.PQXDH.Refinement
  (PreKeyFields parsePreKeyWire preKeyWire wirePrekeyTag)
open DY.Libsignal.TripleRatchet (TREvent TRSignalMsg TRState parseTrSignalMsg)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds BytesMatchEntry DrawsMatch EnvMatches Explains FaithfulDecodedSignalMsg
   FaithfulInner FaithfulSignalMsgFields FaithfulWireMacAnd Ghost GhostWF GhostAndSemMatchSetup
   MatchesEvents MatchesEventsAt ModelRunWF OpaqueSymbolSemantics OpkNamed OutputsMatch
   PathFaithfulAt PreKeyBundleLayoutMatches PreKeyRecvMatches PreKeyRecvOpkMatches PreKeyRep
   ProtocolSetup ReadsFaithfully RunMatches RunRejected SendMatches Step StepsStateFaithful
   StepsWF VisByteLayout VisEntry VisEventKind aliceDraws aliceVis bobDoneBaseKeys bobOpkPk bobVis
   bundlePreKeyIds clamp decVis ecKey encDraws encSendEntry exposures gamma gamma' inputKind
   kyberCoinEntries kyberKey lastSent newIndices newRandoms nextBundleIds pendingPreKey
   pqExposureAt preKeyRepresentationsOn pubBytes randTerm received receivedPlaintext
   recvRepresentationsOn rngEntry runSteps runTrace runWrapped sessionBaseKeys
   sessionHandshakeEvents setupRandoms setupTrace spqrHeaded stepIn stepView trExposureAt)
open DY.Libsignal.Composed.Refinement.Cli
  (DirectorySnapshot RealSpqrMatch aliceUuid bobUuid realCliHooks serializeAddresses)
open DY.Libsignal.Composed.Refinement.Keygen
  (BundlePreKeyIdsKg BytesMatchEntryKeygen CliEventKg DrawsMatchKeygen EnvMatchesKeygen
   ExplainsKeygen ExternContractsHoldKeygen FitsCmdKg GhostWFKeygen KeygenBoot KeygenPublicMatches
   KeygenSetup MatchesEventsAtKeygen MatchesEventsKeygen MatchesSetupPeerKg ModelRunWFN
   OutputsMatchKeygen PathFaithfulAtKg PreKeyRecvMatchesKeygen RealPrimsMatchKg
   ReadsFaithfullyKeygen RunMatchesKeygen RunRejectedKg SendMatchesKeygen bobDoneBaseKeysKg
   bobDoneLrBaseKeysKg bobPqskTerm? bundlePreKeyIdsKg inputKindKg keygenIkSec keygenLrKyberNonce
   keygenLrKyberSeed keygenOpkSec keygenOtKyberNonce keygenOtKyberSeed keygenRegId keygenSpkNonce
   keygenSpkSec nextBobBaseKeyKg nextBundleIdsKg preKeyRepresentationsOnKeygen realKemPk
   realOpaqueSem runTraceN runWrappedKg setupRandomsAtN setupTraceN)
open Symbolic.BugInjection (PQXDHSpqrSetup)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned compRecordsReal)
open Symbolic.Swarm.COMPOSED.CompPresPQXDH (at?_append_eq at?_append_of_lt)
open Symbolic.Swarm.CREF.TR (EvE NetE setupRandoms_length setupTrace_reachable)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase (runSteps_append runSteps_le step_le_next)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy baseLen checkEnvEventClean checkEventsCompat checkEventsCompatAt
   checkRunEventCompat cliSetupMatchesRealPinned_of_keygen cmdEq_eq_true_iff
   envEventEq_eq_true_iff extractBobPub_of_partyPublicMatches kyber1024KeyPair_snd_length
   patchInterpForKeygen patchInterpForKeygen_pubBytes preKeyWireReencodeIds_sound
   realSpqrMatch_bridgeSem setupLeakForbiddenBytes setupRandomsAtN_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TraceRunKit
  (TREvE aliceStart_run_shape append_length at?_of_ge expose_step_cases exposures_kind_leak
   exposures_self getEventAt_append_other getEventAt_eq_map getKey_run_cases guardTrace_run_eq
   logEvent_sendMessage_run run_getKey_of stepIn_next_eq stepsWF_append)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (concat_inj rec_eq_concretizeAll termDepth termDepth_dhPk termDepth_rand)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs
  (ProjCfg SafeTerm projGhost projTerm projTerm_kdf projTerm_trunc)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProj
  (ProjHyps gamma_projTerm ghostAndSemMatchSetup_projGhost projGhost_addr_projTerm
   projHyps_of_compat projTerm_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjAlg
  (projTRSignalMsg safeTerm_verify_bob_eq_true)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSim
  (TermSafe TraceDepthLe TraceRel baseTotal le_listMax maxDepthOfTrace maxDepthOfVis padNetSteps
   padNetSteps_invisible padNetSteps_stateLoad?_none projStep projStep_cls projStep_party?
   projStep_stateLoad? projVisEntry projVisLayout parseTrSignalMsg_termDepth_lt stepView_projStep
   stepsWF_padNetSteps termSafe_dhPk termSafe_mono termSafe_of_projKnowsInv
   termSafe_parseTrSignalMsg termSafe_randTerm_22 termSafe_randTerm_ge traceDepthLe_maxDepthOfTrace
   traceDepthLe_mono_M traceDepthLe_of_le traceRel_attackerKnows_fwd traceRel_bobDoneBaseKeys
   traceRel_getMessageSentAt_inv traceRel_setup visEntry_preKeyInner_depth visEntry_term_depth)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSimRuns
  (messageEncryptAbort_ok_false sim_aliceStart sim_bobStart sim_exposeKey sim_exposeSkipped
   sim_exposeSpqr sim_messageDecrypt sim_messageDecryptSkipped sim_messageEncrypt sim_network)

/-! ## 1. Compromise Exclusion, Setup Randoms, and `checkRunEventCompat` Decomposition -/

abbrev VisDepthOk (M : Nat) (vis : List VisEntry) : Prop :=
  ∀ v ∈ vis, (∀ t ∈ v.terms, termDepth t ≤ M) ∧
    ∀ eks, v.layout = .preKeyInner eks → ∀ ek ∈ eks, termDepth ek ≤ M

abbrev RngMeta (cfg : ProjCfg) (vis : List VisEntry) : Prop :=
  ∀ v ∈ vis, v.kind = .rng →
    ∀ t ∈ v.terms, ∃ ts n, t = randTerm ts n ∧ baseTotal cfg.w.withOpk ≤ ts

abbrev SendMeta (cfg : ProjCfg) (vis : List VisEntry) : Prop :=
  ∀ v ∈ vis, v.kind = .send →
    (v.layout = .preKeySend → ∀ ek ct msg, v.terms = [ek, ct, msg] →
      ∃ pm, parseTrSignalMsg msg = some pm ∧
        parseTrSignalMsg (projTerm cfg msg) = some (projTRSignalMsg cfg pm) ∧
        SafeTerm cfg pm.wire ∧ termDepth pm.wire ≤ cfg.M) ∧
    (v.layout = .whisper → ∀ msg, v.terms = [msg] →
      ∃ pm, parseTrSignalMsg msg = some pm ∧
        parseTrSignalMsg (projTerm cfg msg) = some (projTRSignalMsg cfg pm) ∧
        SafeTerm cfg pm.wire ∧ termDepth pm.wire ≤ cfg.M)

private theorem gamma_randTerm_fp (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts n : Nat) (hn : n ≠ 0) :
    gamma interp S g (randTerm ts n) = g.σ ts n :=
  @Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma_randTerm_nz interp S g ts n hn

/-- Setup random slot values for `cfg.gN.σ` derived from `ProjHyps cfg`. -/
theorem projHyps_sigma_base (cfg : ProjCfg) (h : ProjHyps cfg) :
    cfg.gN.σ 0 32 = keygenIkSec cfg.ks.coinsA ∧
    cfg.gN.σ 5 32 = keygenIkSec cfg.ks.coinsB ∧
    cfg.gN.σ 10 32 = keygenSpkSec cfg.ks.coinsB ∧
    cfg.gN.σ 11 64 = keygenSpkNonce cfg.ks.coinsB ∧
    cfg.gN.σ 16 64 = keygenLrKyberSeed cfg.ks.coinsB ∧
    cfg.gN.σ 17 64 = keygenLrKyberNonce cfg.ks.coinsB ∧
    cfg.gN.σ cfg.baseA 32 = keygenSpkSec cfg.ks.coinsA ∧
    cfg.gN.σ (cfg.baseA + 1) 64 = keygenSpkNonce cfg.ks.coinsA ∧
    cfg.gN.σ (cfg.baseA + 6) 64 = keygenLrKyberSeed cfg.ks.coinsA ∧
    cfg.gN.σ (cfg.baseA + 7) 64 = keygenLrKyberNonce cfg.ks.coinsA ∧
    (cfg.w.withOpk = true →
      cfg.gN.σ 22 32 = keygenOpkSec cfg.ks.coinsB 0 ∧
      cfg.gN.σ 26 64 = keygenOtKyberSeed cfg.ks.coinsB 0 ∧
      cfg.gN.σ 27 64 = keygenOtKyberNonce cfg.ks.coinsB 0) := by
  have hr := setupRandomsAtN_eq cfg.ks h.hNe h.hnA h.hnB
  have hmem : ∀ p, p ∈ setupRandomsAtN cfg.ks → cfg.gN.σ p.1 p.2 = cfg.ks.fresh p.1 p.2 := h.hgσ
  have hbase6 : ∀ p ∈ [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)],
      cfg.gN.σ p.1 p.2 = cfg.ks.fresh p.1 p.2 := fun p hp =>
    hmem p (by rw [hr]; cases cfg.w.withOpk <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢;
       rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
  refine ⟨hbase6 (0, 32) (by simp), hbase6 (5, 32) (by simp), hbase6 (10, 32) (by simp),
    hbase6 (11, 64) (by simp), hbase6 (16, 64) (by simp), hbase6 (17, 64) (by simp), ?_⟩
  cases hw : cfg.w.withOpk <;> simp [hw, ProjCfg.baseA] at hr ⊢
  · exact ⟨by rw [hmem (22, 32) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw],
      by rw [hmem (23, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw],
      by rw [hmem (28, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw],
      by rw [hmem (29, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]⟩
  · exact ⟨by rw [hmem (32, 32) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw],
      by rw [hmem (33, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw],
      by rw [hmem (38, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw],
      by rw [hmem (39, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw],
      by rw [hmem (22, 32) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw],
      by rw [hmem (26, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw],
      by rw [hmem (27, 64) (by rw [hr]; simp)]; simp [KeygenSetup.fresh, h.hnB, hw]⟩

/-- Any `.exposeKey` / `.exposeSpqr` / `.exposeSkipped` step producing a singleton `stepView`
necessarily succeeded (`s.ok tr = true`). -/
theorem expose_ok_of_stepView_cons {s : Step} {tr : ExecTrace} {v : VisEntry}
    (hs : (∃ me idx k, s = .exposeKey me idx k) ∨ (∃ me idx, s = .exposeSpqr me idx) ∨
          (∃ idx, s = .exposeSkipped idx))
    (hvis : stepView s tr false = [v]) :
    s.ok tr = true := by
  rcases expose_step_cases (tr := tr) hs with ⟨_, hnext⟩ | ⟨hok, _⟩
  · have hemp : stepView s tr false = [] := by
      rcases hs with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [stepView, hnext]
    rw [hemp] at hvis; cases hvis
  · exact hok

/-- Under `checkEnvEventClean ks w (.leak p k) = true`, a `.leak` event cannot be matched by any
of the four PQXDH pre-key/identity compromise steps (`compromiseIK/SPK/PQSPK/OPK`); only `TRState`
exposures (`exposeKey`, `exposeSpqr`, `exposeSkipped`) are possible. -/
theorem env_leak_is_expose {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {s : Step} {p : Participant} {k : HwBytes} {vis : List VisEntry}
    (h : ProjHyps cfg) (hr : TraceRel cfg trN tr0)
    (hclean : checkEnvEventClean cfg.ks cfg.w (.leak p k) = true)
    (hEnv : EnvMatchesKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN cfg.gN
      trN s (.leak p k) vis) :
    (∃ me idx kc, s = .exposeKey me idx kc) ∨
    (∃ me idx, s = .exposeSpqr me idx) ∨
    (∃ idx, s = .exposeSkipped idx) := by
  obtain ⟨_, hleak, _, hvis, v, hv_eq, hbme⟩ := hEnv
  have hcl : k.length ≠ 3169 ∧
      ∀ b ∈ setupLeakForbiddenBytes cfg.ks cfg.w, k ≠ b ∧ k ≠ clamp b := by
    unfold checkEnvEventClean at hclean
    simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at hclean
    exact ⟨hclean.1, fun b hb => hclean.2 b hb⟩
  have hsig := projHyps_sigma_base cfg h
  have hpq_at : ∀ (ev : PQXDHEvent) (sk : DY.Bytes),
      ((trN.append (EvE ev)).append (NetE sk)).getEventAt PQXDHEvent trN.length = some ev ∧
      ((trN.append (EvE ev)).append (NetE sk)).getMessageSentAt (trN.length + 1) = some sk :=
    fun ev sk =>
      ⟨by rw [DY.Trace.getEventAt_eq_1, at?_append_of_lt _ (NetE sk) (by simp), at?_append_eq],
       by rw [DY.Trace.getMessageSentAt_eq_1, ← append_length trN (EvE ev), at?_append_eq]⟩
  have hcomp_contradict : ∀ (ev : PQXDHEvent) (sk : DY.Bytes) (pq : Bool),
      s.next trN = (trN.append (EvE ev)).append (NetE sk) →
      stepView s trN false = exposures trN (s.next trN) →
      pqExposureAt ((trN.append (EvE ev)).append (NetE sk)) trN.length =
        some ⟨.leak, [sk], .leakPq pq, some trN.length⟩ →
      (pq = false → gamma cfg.interp cfg.SN cfg.gN sk ∈ setupLeakForbiddenBytes cfg.ks cfg.w) →
      False := by
    intro ev sk pq hnext hsv hpq hforb
    set tr2 := (trN.append (EvE ev)).append (NetE sk)
    have hni : newIndices trN tr2 = [trN.length, trN.length + 1] := by
      unfold newIndices; simp only [tr2, append_length, Nat.add_assoc, Nat.add_sub_cancel_left]; rfl
    have hpq2 : pqExposureAt tr2 (trN.length + 1) = none := by
      unfold pqExposureAt
      rw [getEventAt_append_other (Ev := PQXDHEvent) _ (NetE sk) rfl, getEventAt_eq_map,
        at?_of_ge (by simp)]; rfl
    have htr_none : ∀ j, trN.length ≤ j → trExposureAt tr2 j = none := fun j hj => by
      unfold trExposureAt
      rw [getEventAt_append_other (Ev := TREvent) _ (NetE sk) rfl,
        getEventAt_append_other (Ev := TREvent) _ (EvE ev) rfl, getEventAt_eq_map, at?_of_ge hj]; rfl
    have hexp_eq : exposures trN tr2 = [⟨.leak, [sk], .leakPq pq, some trN.length⟩] := by
      unfold exposures; rw [hni]
      simp [hpq, hpq2, htr_none trN.length (Nat.le_refl _), htr_none (trN.length + 1) (by omega)]
    rw [hnext, hexp_eq] at hsv; rw [hv_eq] at hvis
    have hv_eq' : v = ⟨.leak, [sk], .leakPq pq, some trN.length⟩ := by
      have := hvis.trans hsv; injection this
    subst hv_eq'; unfold BytesMatchEntryKeygen at hbme
    cases pq with
    | true =>
      simp only [↓reduceIte] at hbme; obtain ⟨_, _, hk_eq⟩ := hbme.2
      exact hcl.1 (by rw [hk_eq, kyberKey, List.length_cons, kyber1024KeyPair_snd_length])
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hbme; obtain ⟨_, ht, hk_eq⟩ := hbme.2
      injection ht with ht'; subst ht'; have hfm := hcl.2 _ (hforb rfl)
      exact hk_eq.elim hfm.1 hfm.2
  have hcomp_std : ∀ {q : Participant} {idx : Nat} {kk : DY.Libsignal.PQXDH.KeyKind}
      (mkEv : DY.Bytes → PQXDHEvent) (pq : Bool),
      stepView s trN false = exposures trN (s.next trN) →
      s.next trN = ((do
        let sk ← DY.Libsignal.PQXDH.getKey q idx kk
        DY.ProtocolEvent.logEvent (mkEv sk)
        DY.Network.sendMessage sk).run trN).2.val →
      (∀ sk, pqExposureAt ((trN.append (EvE (mkEv sk))).append (NetE sk)) trN.length =
        some ⟨.leak, [sk], .leakPq pq, some trN.length⟩) →
      (∀ sk, pq = false → trN.getLocalStateAt PQXDHState idx = some ⟨q, { kind := kk, sk := sk }⟩ →
        gamma cfg.interp cfg.SN cfg.gN sk ∈ setupLeakForbiddenBytes cfg.ks cfg.w) →
      False := by
    intro q idx kk mkEv pq hsv hnext_eq hpq_ev hforb
    have hne : s.next trN ≠ trN := fun heq => by
      rw [hv_eq] at hvis; rw [hsv, heq, exposures_self] at hvis; cases hvis
    rw [hnext_eq] at hne; have hgk := getKey_run_cases q idx kk trN
    rw [DY.Traceful.run_bind] at hne hnext_eq
    rcases h1 : (DY.Libsignal.PQXDH.getKey q idx kk).run trN with ⟨o, tr1⟩
    rw [h1] at hgk hne hnext_eq; dsimp only at hgk hne hnext_eq
    rcases o with _ | sk
    · exact absurd hgk.1 hne
    · dsimp only at hnext_eq; rw [hgk.1] at hnext_eq
      exact hcomp_contradict (mkEv sk) sk pq (hnext_eq.trans (logEvent_sendMessage_run _ sk trN).2)
        hsv (hpq_ev sk) (fun hpqf => hforb sk hpqf (hgk.2 sk rfl))
  cases s with
  | exposeKey me idx kc => exact Or.inl ⟨me, idx, kc, rfl⟩
  | exposeSpqr me idx => exact Or.inr (Or.inl ⟨me, idx, rfl⟩)
  | exposeSkipped idx => exact Or.inr (Or.inr ⟨idx, rfl⟩)
  | compromiseIK q idx =>
    exact False.elim <| hcomp_std (kk := .identity) (fun sk => .CompromisedIK q (DY.DiffieHellman.dhPk sk)) false
      (by simp [stepView]) (stepIn_next_eq DY.Libsignal.PQXDH.compromiseIK.reachability (q, idx) trN)
      (fun sk => by unfold pqExposureAt; rw [(hpq_at _ sk).1, (hpq_at _ sk).2]; rfl) fun sk _ hst => by
        rcases hr.pqSt_trN idx _ hst with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ |
          ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> (try cases heq)
        · rw [gamma_randTerm_fp _ _ _ 0 32 (by decide), hsig.1]; simp [setupLeakForbiddenBytes]
        · rw [gamma_randTerm_fp _ _ _ 5 32 (by decide), hsig.2.1]; simp [setupLeakForbiddenBytes]
  | compromiseSPK q idx =>
    exact False.elim <| hcomp_std (kk := .signedPrekey) (fun sk => .CompromisedSPK q (DY.DiffieHellman.dhPk sk)) false
      (by simp [stepView]) (stepIn_next_eq DY.Libsignal.PQXDH.compromiseSPK.reachability (q, idx) trN)
      (fun sk => by unfold pqExposureAt; rw [(hpq_at _ sk).1, (hpq_at _ sk).2]; rfl) fun sk _ hst => by
        rcases hr.pqSt_trN idx _ hst with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ |
          ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> (try cases heq)
        · rw [gamma_randTerm_fp _ _ _ 10 32 (by decide), hsig.2.2.1]; simp [setupLeakForbiddenBytes]
        · rw [gamma_randTerm_fp _ _ _ cfg.baseA 32 (by decide), hsig.2.2.2.2.2.2.1]
          simp [setupLeakForbiddenBytes]
  | compromisePQSPK q idx =>
    exact False.elim <| hcomp_std (kk := .pqPrekey) (fun sk => .CompromisedPQSPK q (DY.PQKem.kemPk sk)) true
      (by simp [stepView]) (stepIn_next_eq DY.Libsignal.PQXDH.compromisePQSPK.reachability (q, idx) trN)
      (fun sk => by unfold pqExposureAt; rw [(hpq_at _ sk).1, (hpq_at _ sk).2]; rfl) (fun _ hc => nomatch hc)
  | compromiseOPK q idx =>
    exfalso
    have hne' : ((DY.Libsignal.PQXDH.compromiseOPK q idx).run trN).2.val ≠ trN := fun heq => by
      rw [hv_eq] at hvis
      have hnx : (Step.compromiseOPK q idx).next trN = trN :=
        (stepIn_next_eq DY.Libsignal.PQXDH.compromiseOPK.reachability (q, idx) trN).trans heq
      have hsv : stepView (.compromiseOPK q idx) trN false = exposures trN ((Step.compromiseOPK q idx).next trN) := by
        simp [stepView]
      rw [hsv, hnx, exposures_self] at hvis; cases hvis
    have hgk := getKey_run_cases q idx .oneTimePrekey trN
    unfold DY.Libsignal.PQXDH.compromiseOPK at hne'; rw [DY.Traceful.run_bind] at hne'
    rcases h1 : (DY.Libsignal.PQXDH.getKey q idx .oneTimePrekey).run trN with ⟨o, tr1⟩
    rw [h1] at hgk hne'; dsimp only at hgk hne'
    rcases o with _ | sk
    · exact absurd hgk.1 hne'
    · dsimp only at hne'; rw [hgk.1, DY.Traceful.run_bind] at hne'
      have hgt := guardTrace_run_eq (fun tr => !DY.Libsignal.PQXDH.opkUsedB tr q (DY.DiffieHellman.dhPk sk)) trN
      rcases hgt' : (DY.Libsignal.TripleRatchet.guardTrace _).run trN with ⟨o2, tr2⟩
      rw [hgt'] at hgt hne'; dsimp only at hgt hne'
      by_cases hu : (!DY.Libsignal.PQXDH.opkUsedB trN q (DY.DiffieHellman.dhPk sk)) = true
      · simp only [hu, ↓reduceIte] at hgt; rcases hgt with ⟨rfl, htr2⟩
        have hnext : (Step.compromiseOPK q idx).next trN =
            (trN.append (EvE (.CompromisedOPK q (DY.DiffieHellman.dhPk sk)))).append (NetE sk) := by
          unfold Step.next Step.toInput
          rw [stepIn_next_eq DY.Libsignal.PQXDH.compromiseOPK.reachability (q, idx) trN]
          dsimp only [DY.Libsignal.PQXDH.compromiseOPK.reachability, DY.Libsignal.PQXDH.compromiseOPK]
          rw [DY.Traceful.run_bind, h1]; dsimp only; rw [hgk.1, DY.Traceful.run_bind, hgt']; dsimp only
          rw [htr2]; exact (logEvent_sendMessage_run _ sk trN).2
        refine hcomp_contradict _ sk false hnext (by simp [stepView])
          (by unfold pqExposureAt; rw [(hpq_at _ sk).1, (hpq_at _ sk).2]; rfl) fun _ => ?_
        rcases hr.pqSt_trN idx _ (hgk.2 sk rfl) with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ |
          ⟨hw, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> (try cases heq)
        rw [gamma_randTerm_fp _ _ _ 22 32 (by decide), (hsig.2.2.2.2.2.2.2.2.2.2 hw).1]
        simp [setupLeakForbiddenBytes, hw]
      · simp only [hu] at hgt; rcases hgt with ⟨rfl, htr2⟩; exact absurd htr2 hne'
  | _ => cases hleak

/-- Exit-0 equivalence across `checkRunEventCompat`. -/
theorem checkRunEventCompat_exit0_iff {w : PQXDHSpqrSetup}
    {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds} {evKg ev0 : RunEvent}
    (hcompat : checkRunEventCompat w idsKg ids0 evKg ev0 = true) :
    (∃ o, evKg.exit = some (0, o)) ↔ (∃ o, ev0.exit = some (0, o)) := by
  unfold checkRunEventCompat at hcompat; simp only [Bool.and_eq_true] at hcompat
  have hm := hcompat.2
  cases hcmd : evKg.cmd <;> rw [hcmd] at hm
  · cases hm
  · simp only [Bool.and_eq_true, beq_iff_eq] at hm; rw [hm.1.1.1.1.1.1.1.1]
  · simp only [Bool.and_eq_true] at hm; have hme := hm.2
    constructor <;> rintro ⟨o, ho⟩ <;> rw [ho] at hme
    · rcases he0 : ev0.exit with _ | ⟨_ | _, o0⟩ <;>
        [(rw [he0] at hme; cases hme); exact ⟨o0, rfl⟩; (rw [he0] at hme; simp at hme)]
    · rcases heKg : evKg.exit with _ | ⟨_ | _, oKg⟩ <;>
        [(rw [heKg] at hme; cases hme); exact ⟨oKg, rfl⟩; (rw [heKg] at hme; simp at hme)]
  · simp only [Bool.and_eq_true, beq_iff_eq] at hm; rw [hm.1.1]

private theorem checkRunEventCompat_recv_pKg {w : PQXDHSpqrSetup}
    {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds} {evKg ev0 : RunEvent}
    {peer : CryptoVerification.SignalSession.Address} {pKg : PreKeyFields}
    (hcmd : evKg.cmd = .recv peer)
    (hcompat : checkRunEventCompat w idsKg ids0 evKg ev0 = true)
    (hpKg : parsePreKeyWire evKg.input = some pKg) :
    ∃ p0, parsePreKeyWire ev0.input = some p0 ∧
      pKg.baseKey = p0.baseKey ∧ pKg.kyberCiphertext = p0.kyberCiphertext ∧
      pKg.message = p0.message ∧ pKg.version = p0.version ∧ pKg.identityKey = p0.identityKey ∧
      pKg.inner = p0.inner ∧
      ((∃ out, evKg.exit = some (0, out)) → pKg.version = 4 →
        evKg.party = "bob" ∧ p0.signedPreKeyId = w.spkId ∧
        pKg.kyberPreKeyId = some 1#32 ∧ p0.kyberPreKeyId = some w.kpkId ∧
        ((pKg.preKeyId = none ∧ p0.preKeyId = none) ∨
         (w.withOpk = true ∧ pKg.preKeyId = some 1#32 ∧ p0.preKeyId = some w.opkId))) := by
  unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat
  simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
  by_cases heq : evKg.input = ev0.input
  · have hp0 : parsePreKeyWire ev0.input = some pKg := by rwa [← heq]
    refine ⟨pKg, hp0, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨out, hex⟩ hv4 => ?_⟩
    simp only [heq, ↓reduceIte, hp0, Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, beq_iff_eq] at hcompat
    rcases hcompat.2.2 with (hnot0 | hnv4) | ⟨⟨⟨⟨⟨hb, hspk⟩, hk1⟩, hk0⟩, hopk⟩⟩
    · rw [hex] at hnot0; exact absurd rfl hnot0
    · exact absurd hv4 hnv4
    · exact ⟨hb.1, hspk, hk1, hk0, hopk.elim (fun h => Or.inl ⟨h, h⟩) (fun ⟨⟨hw, h1⟩, h2⟩ => Or.inr ⟨hw, h1, h2⟩)⟩
  · simp only [heq, ↓reduceIte, hpKg] at hcompat
    cases hp0 : parsePreKeyWire ev0.input with
    | none => rw [hp0] at hcompat; cases hcompat.2.2
    | some p0 =>
      rw [hp0] at hcompat; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcompat
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hbk⟩, hct⟩, hmsg⟩, hv⟩, hik⟩, hinn⟩, _⟩, hspk⟩, hk1⟩, hk0⟩, hopk⟩ := hcompat.2.2
      exact ⟨p0, rfl, hbk, hct, hmsg, hv, hik, hinn, fun _ _ =>
        ⟨hb, hspk, hk1, hk0, hopk.elim Or.inl (fun ⟨⟨hw, h1⟩, h2⟩ => Or.inr ⟨hw, h1, h2⟩)⟩⟩

private theorem checkRunEventCompat_recv_p0 {w : PQXDHSpqrSetup}
    {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds} {evKg ev0 : RunEvent}
    {peer : CryptoVerification.SignalSession.Address} {p0 : PreKeyFields}
    (hcmd : evKg.cmd = .recv peer)
    (hcompat : checkRunEventCompat w idsKg ids0 evKg ev0 = true)
    (hp0 : parsePreKeyWire ev0.input = some p0) :
    ∃ pKg, parsePreKeyWire evKg.input = some pKg ∧
      pKg.baseKey = p0.baseKey ∧ pKg.message = p0.message ∧
      ((∃ out, evKg.exit = some (0, out)) → pKg.version = 4 → pKg.kyberPreKeyId = some 1#32) := by
  have ⟨pKg, hpKg⟩ : ∃ pKg, parsePreKeyWire evKg.input = some pKg := by
    by_cases heq : evKg.input = ev0.input
    · exact ⟨p0, by rwa [heq]⟩
    · unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat
      simp only [heq, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcompat
      cases hpKg : parsePreKeyWire evKg.input <;> [ (rw [hpKg] at hcompat; cases hcompat.2.2); exact ⟨_, rfl⟩ ]
  obtain ⟨p0', hp0', hbk, _, hmsg, _, _, _, hv4⟩ := checkRunEventCompat_recv_pKg hcmd hcompat hpKg
  have := Option.some.inj (hp0'.symm.trans hp0); subst this
  exact ⟨pKg, hpKg, hbk, hmsg, fun hex h4 => (hv4 hex h4).2.2.1⟩

private theorem aliceStart_not_ot_of_compat {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {a b : Participant} {idStateIdx regIdxB : Nat} {bh : BundleHandles}
    {evKg ev0 : RunEvent} {vis : List VisEntry}
    {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds} {bobBk : Option HwBytes}
    (h : ProjHyps cfg) (hr : TraceRel cfg trN tr0)
    (hRun : RunMatchesKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN cfg.gN
      trN (.aliceStart a b idStateIdx regIdxB bh) evKg vis idsKg bobBk)
    (hcompat : checkRunEventCompat cfg.w idsKg ids0 evKg ev0 = true) :
    trN.getMessageSentAt bh.pqpkSig ≠ some ProjCfg.extraSigOtB := by
  intro hOt
  obtain ⟨_, _, hfits, hb, hok, _, hvis, inp, _, _, hv_eq, hbme, _, _, _, _⟩ := hRun
  cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits)
  unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat
  simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
  have hkpk_ev : DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub evKg.input = kyberKey cfg.w.kyberPk := hcompat.2.2
  obtain ⟨_, ikB, vkB, spk, spkSig, pqpk, pqpkSig, _, honB, _, _, _, _, _, _, hreg_ev,
    hspk_net, hspkSig_net, hpqpk_net, hpqpkSig_net, _, hverPq, _, _⟩ := aliceStart_run_shape hok
  have hvkB : vkB = DY.Signature.vk (randTerm 5 32) := by
    rcases hr.idReg_eq regIdxB b ikB vkB honB hreg_ev with ⟨_, hpb, _, _, _⟩ | ⟨_, _, _, hvk, _⟩
    · exact absurd (hb.symm.trans hpb) h.hNe.symm
    · exact hvk
  have hsig_eq : pqpkSig = ProjCfg.extraSigOtB := Option.some.inj (hpqpkSig_net.symm.trans hOt)
  rw [hvkB] at hverPq
  rcases safeTerm_verify_bob_eq_true cfg (traceRel_getMessageSentAt_inv hr hpqpkSig_net).1 hverPq with
    ⟨h1', _⟩ | ⟨h2', _⟩ | ⟨hw, _, hm⟩
  · rw [hsig_eq] at h1'
    have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp
      (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp h1')))
    dsimp only at hts; omega
  · rw [hsig_eq] at h2'
    have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp
      (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp h2')))
    dsimp only at hts; omega
  · have hpqpk_eq : pqpk = DY.PQKem.kemPk (randTerm 26 64) := (concat_inj hm).2
    have hinp_eq : inp = ⟨.recv, received trN ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList), .bundle, none⟩ := by
      rw [hv_eq] at hvis; simp only [stepView, hok, ↓reduceIte, aliceVis, List.cons_append] at hvis; injection hvis
    have hrec : received trN ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList) =
        [spk, spkSig, pqpk, pqpkSig] ++ (bh.opk.bind fun i => trN.getMessageSentAt i).toList := by
      unfold received; simp only [List.filterMap_append, List.filterMap_cons, hspk_net, hspkSig_net, hpqpk_net, hpqpkSig_net]
      cases bh.opk with | none => rfl | some i => cases hgi : trN.getMessageSentAt i <;> simp [hgi]
    rw [hinp_eq, hrec] at hbme
    have hkpk_gam : DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub evKg.input = kyberKey (gamma cfg.interp cfg.SN cfg.gN pqpk) := by
      unfold BytesMatchEntryKeygen at hbme
      cases hop : (bh.opk.bind fun i => trN.getMessageSentAt i) <;>
        simp only [hop, Option.toList_none, Option.toList_some, List.append_nil, List.cons_append, List.nil_append,
          DY.Libsignal.Composed.Refinement.Keygen.PreKeyBundleLayoutMatchesKg,
          DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg] at hbme <;>
        exact hbme.2.1.2.2.2.1
    have hgam_ot : gamma cfg.interp cfg.SN cfg.gN pqpk = realKemPk (keygenOtKyberSeed cfg.ks.coinsB 0) := by
      rw [hpqpk_eq]
      have hkp := congrArg DY.Libsignal.Composed.Refinement.ConcretizedTerm.bytes
        (Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_kemPk cfg.interp cfg.SN cfg.gN (randTerm 26 64))
      change (gamma' cfg.interp cfg.SN cfg.gN (DY.PQKem.kemPk (randTerm 26 64))).bytes = _
      rw [hkp]; dsimp only [DY.Libsignal.Composed.Refinement.opaqueNode, ProjCfg.SN, realOpaqueSem]
      change realKemPk (gamma cfg.interp cfg.SN cfg.gN (randTerm 26 64)) = _
      rw [gamma_randTerm_fp _ _ _ 26 64 (by decide), ((projHyps_sigma_base cfg h).2.2.2.2.2.2.2.2.2.2 hw).2.1]
    rw [hgam_ot, hkpk_ev] at hkpk_gam; exact h.hbobPub.hotNe hw (List.cons.inj hkpk_gam).2.symm

private theorem preKeyRecv_bme_has_v4 {cfg : ProjCfg} {k : VisEventKind} {b : HwBytes}
    {ts : List DY.Bytes} {anc : Option Nat} {idsKg : Option BundlePreKeyIdsKg}
    (hbme : BytesMatchEntryKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN cfg.gN
      k b ⟨.recv, ts, .preKeyRecv, anc⟩ idsKg) :
    ∃ p, parsePreKeyWire b = some p ∧ p.version = 4 := by
  unfold BytesMatchEntryKeygen at hbme
  rcases ts with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;>
    first | (cases hbme.2; done) | (obtain ⟨⟨p, hp, _, _, _, hv4, _⟩, _⟩ := hbme.2; exact ⟨p, hp, hv4⟩)

private theorem bobStart_lr_of_compat {cfg : ProjCfg} {trN : ExecTrace}
    {b a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles}
    {regIdxA pqIdx : Nat} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {spqrMsgIdx : UInt32}
    {evKg ev0 : RunEvent} {vis : List VisEntry}
    {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds} {bobBk : Option HwBytes}
    (hB : cfg.ks.bob = "bob")
    (hRun : RunMatchesKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN cfg.gN
      trN (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) evKg vis idsKg bobBk)
    (hcompat : checkRunEventCompat cfg.w idsKg ids0 evKg ev0 = true) :
    trN.getLocalStateAt PQXDHState kh.pqspk = some ⟨b, { kind := .pqPrekey, sk := randTerm 16 64 }⟩ := by
  obtain ⟨_, hpty, hfits, _, hok, hexit, hvis, inp, _, _, hv_eq, hbme, _, _, _, hpf⟩ := hRun
  cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits)
  have hinp_eq : inp = ⟨.recv, received trN [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh trN).toList, .preKeyRecv, none⟩ := by
    rw [hv_eq] at hvis; simp only [stepView, hok, ↓reduceIte, bobVis, List.cons_append] at hvis; injection hvis
  obtain ⟨p, hp, hv4⟩ := preKeyRecv_bme_has_v4 (hinp_eq ▸ hbme)
  obtain ⟨_, _, _, _, _, _, _, _, hv4c⟩ := checkRunEventCompat_recv_pKg hcmd hcompat hp
  obtain ⟨hpbob, _, hkid1, _, _⟩ := hv4c hexit hv4
  have hb_eq : b = cfg.ks.bob := by rw [Option.some.inj hpty, hpbob, hB]
  have hget := (hpf p hp).2.2.1 1#32 (randTerm 16 64) hkid1 rfl
  rw [← hb_eq] at hget; exact (getKey_run_cases b kh.pqspk .pqPrekey trN).2 (randTerm 16 64) hget

/-! ## 2. Entry, Draw, Output, Faithfulness, and Path-Faithfulness Projection -/

private theorem spqrHeaded_trunc8_kdf (a b : DY.Bytes) :
    spqrHeaded (DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)) = false := by
  let z : DY.Trunc.Trunc8.SubF DY.Bytes := ⟨DY.KdfExtract.kdfExtract a b⟩
  change spqrHeaded z.pack = false; unfold spqrHeaded
  simp (disch := decide) only [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none,
    Option.isSome_none, Bool.or_self]

private theorem pubBytes_ikA_eq (cfg : ProjCfg) (h : ProjHyps cfg) :
    pubBytes cfg.interp' (DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes
        (compRecordsReal cfg.interp' cfg.w)) =
      pubBytes cfg.interp (keygenIkSec cfg.ks.coinsA) := by
  have hsec0 : DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes
      (compRecordsReal cfg.interp' cfg.w) = cfg.w.aliceId := by
    unfold DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes DY.Libsignal.Composed.Refinement.secretBytes
    rw [Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.compRecordsReal_randomsAt]
    cases cfg.w.withOpk <;> simp [compRecordsReal, PQXDHSpqrSetup.fresh]
  rw [hsec0, h.hikA]; exact patchInterpForKeygen_pubBytes _

private theorem preKeyRecvMatches_proj {cfg : ProjCfg} {ek ct msg : DY.Bytes}
    {evKg ev0 : RunEvent} {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds}
    (h : ProjHyps cfg) (hcmd : ∃ peer, evKg.cmd = .recv peer) (hexit : ∃ out, evKg.exit = some (0, out))
    (hcompat : checkRunEventCompat cfg.w idsKg ids0 evKg ev0 = true)
    (hs_ek : SafeTerm cfg ek) (hd_ek : termDepth ek ≤ cfg.M)
    (hs_ct : SafeTerm cfg ct) (hd_ct : termDepth ct ≤ cfg.M)
    (hs_msg : SafeTerm cfg msg) (hd_msg : termDepth msg ≤ cfg.M)
    (hRec : PreKeyRecvMatchesKeygen cfg.interp cfg.ks cfg.SN cfg.gN evKg.input [ek, ct, msg]) :
    PreKeyRecvMatches cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0 (projGhost cfg)
      ev0.input [projTerm cfg ek, projTerm cfg ct, projTerm cfg msg] := by
  obtain ⟨peer, hcmd_eq⟩ := hcmd
  obtain ⟨pKg, hpKg, hbk, hct, hmsg, hv4, _, _, hikA, _⟩ := hRec
  obtain ⟨p0, hp0, hbk0, hct0, hmsg0, hv0, hik0, _, hv4c⟩ := checkRunEventCompat_recv_pKg hcmd_eq hcompat hpKg
  obtain ⟨_, hspk0, _, hkpk0, hopk0⟩ := hv4c hexit hv4
  refine ⟨p0, hp0, by rw [← hbk0, gamma_projTerm cfg h ek hs_ek hd_ek]; exact hbk,
    by rw [← hct0, gamma_projTerm cfg h ct hs_ct hd_ct]; exact hct,
    by rw [← hmsg0, gamma_projTerm cfg h msg hs_msg hd_msg]; exact hmsg,
    hv0.symm.trans hv4, hspk0, hkpk0, by rw [← hik0, pubBytes_ikA_eq cfg h]; exact hikA, ?_⟩
  rcases hopk0 with ⟨_, h0n⟩ | ⟨hw, _, h0s⟩
  · exact ⟨false, p0, hp0, h0n⟩
  · exact ⟨true, p0, hp0, h0s, hw⟩

private theorem opkNamed_proj {cfg : ProjCfg} {evKg ev0 : RunEvent}
    {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds}
    (hcmd : ∃ peer, evKg.cmd = .recv peer) (hexit : ∃ out, evKg.exit = some (0, out))
    (hcompat : checkRunEventCompat cfg.w idsKg ids0 evKg ev0 = true)
    (hp4 : ∃ p, parsePreKeyWire evKg.input = some p ∧ p.version = 4) {used : Bool}
    (hOpkKg : DY.Libsignal.Composed.Refinement.Keygen.OpkNamedKeygen cfg.ks evKg.input used) :
    OpkNamed (compRecordsReal cfg.interp' cfg.w) ev0.input used := by
  obtain ⟨peer, hcmd_eq⟩ := hcmd; obtain ⟨pKg, hpKg, hv4⟩ := hp4; obtain ⟨p', hp', hused⟩ := hOpkKg
  have := Option.some.inj (hp'.symm.trans hpKg); subst p'
  obtain ⟨p0, hp0, _, _, _, _, _, _, hv4c⟩ := checkRunEventCompat_recv_pKg hcmd_eq hcompat hpKg
  obtain ⟨_, _, _, _, hopk0⟩ := hv4c hexit hv4; refine ⟨p0, hp0, ?_⟩
  cases used with
  | false => rcases hopk0 with ⟨_, h0n⟩ | ⟨_, h1, _⟩ <;> [exact h0n; (rw [hused] at h1; cases h1)]
  | true =>
    obtain ⟨id, hid, _⟩ := hused
    rcases hopk0 with ⟨hnone, _⟩ | ⟨hw, _, h0s⟩ <;> [(rw [hnone] at hid; cases hid); exact ⟨h0s, hw⟩]

private theorem bytesMatchEntry_proj {cfg : ProjCfg} {k : VisEventKind} {bKg b0 : HwBytes}
    {v : VisEntry} {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds}
    (h : ProjHyps cfg) (hregA : keygenRegId cfg.ks.coinsA = cfg.w.regIdA)
    (hs_v : ∀ t ∈ v.terms, SafeTerm cfg t ∧ termDepth t ≤ cfg.M)
    (hlay_safe : match v.layout with
      | .single | .whisper | .fresh _ | .kyberCoin _ | .leakRecord => bKg = b0
      | .bundle =>
        bKg.length = b0.length ∧
        DY.Libsignal.PQXDH.Refinement.BundleBlob.spkPub bKg = DY.Libsignal.PQXDH.Refinement.BundleBlob.spkPub b0 ∧
        DY.Libsignal.PQXDH.Refinement.BundleBlob.spkSig bKg = DY.Libsignal.PQXDH.Refinement.BundleBlob.spkSig b0 ∧
        DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub bKg = DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub b0 ∧
        DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkSig bKg = DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkSig b0 ∧
        DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte bKg = DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte b0 ∧
        DY.Libsignal.PQXDH.Refinement.BundleBlob.opkPub bKg = DY.Libsignal.PQXDH.Refinement.BundleBlob.opkPub b0
      | .preKeySend =>
        ∃ preKg spkKg kpkKg pre0 spk0 kpk0,
          idsKg = some (preKg, spkKg, kpkKg) ∧ ids0 = some (pre0, spk0, kpk0) ∧
          SetupBridge.preKeyWireReencodeIds pre0 spk0 kpk0 bKg b0 = true
      | .preKeyRecv =>
        ∃ evKg ev0 : RunEvent, evKg.input = bKg ∧ ev0.input = b0 ∧
          (∃ peer, evKg.cmd = .recv peer) ∧ (∃ out, evKg.exit = some (0, out)) ∧
          checkRunEventCompat cfg.w idsKg ids0 evKg ev0 = true
      | .preKeyInner eks =>
        (∀ ek ∈ eks, SafeTerm cfg ek ∧ termDepth ek ≤ cfg.M) ∧
        ∀ pKg, parsePreKeyWire bKg = some pKg →
          ∃ p0, parsePreKeyWire b0 = some p0 ∧ p0.version = pKg.version ∧
            p0.identityKey = pKg.identityKey ∧ p0.baseKey = pKg.baseKey ∧ p0.message = pKg.message
      | .unconstrained => True
      | .leakPq _ => False)
    (hbme : BytesMatchEntryKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN cfg.gN
      k bKg v idsKg) :
    BytesMatchEntry cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0 (projGhost cfg)
      k b0 (projVisEntry cfg v) ids0 := by
  obtain ⟨hk, hbody⟩ := hbme; refine ⟨hk, ?_⟩; dsimp only [projVisEntry, projVisLayout]
  have hgv : ∀ t ∈ v.terms, gamma cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg t) =
      gamma cfg.interp cfg.SN cfg.gN t := fun t ht => gamma_projTerm cfg h t (hs_v t ht).1 (hs_v t ht).2
  cases hlay : v.layout with
  | single =>
    rw [hlay] at hbody hlay_safe; subst hlay_safe
    rw [List.map_map, ← hbody]; exact List.map_congr_left hgv
  | whisper | leakRecord =>
    rw [hlay] at hbody hlay_safe; subst hlay_safe; obtain ⟨t, ht, hb⟩ := hbody
    exact ⟨projTerm cfg t, by rw [ht]; rfl, by rw [hgv t (by rw [ht]; simp)]; exact hb⟩
  | bundle =>
    rw [hlay] at hbody hlay_safe
    obtain ⟨hlen, hspkP, hspkS, hkpkP, hkpkS, hhas, hopkP⟩ := hlay_safe
    rcases hts : v.terms with _ | ⟨spk, _ | ⟨spkSig, _ | ⟨pqpk, _ | ⟨pqpkSig, r4⟩⟩⟩⟩ <;>
      rw [hts] at hbody hgv <;> try (cases hbody; done)
    have h4 : ∀ (h5 : DY.Libsignal.Composed.Refinement.Keygen.BundleSignedKeysMatchKg cfg.interp cfg.SN cfg.gN bKg spk spkSig pqpk pqpkSig),
        DY.Libsignal.Composed.Refinement.BundleSignedKeysMatch cfg.interp' cfg.S0 (projGhost cfg) b0
          (projTerm cfg spk) (projTerm cfg spkSig) (projTerm cfg pqpk) (projTerm cfg pqpkSig) := fun ⟨hbL, hbSpk, hbSig, hbKpk, hbKSig⟩ =>
      ⟨hlen.symm.trans hbL, hspkP.symm.trans (by rw [hgv spk (by simp)]; exact hbSpk),
       hspkS.symm.trans (by rw [hgv spkSig (by simp)]; exact hbSig),
       hkpkP.symm.trans (by rw [hgv pqpk (by simp)]; exact hbKpk),
       hkpkS.symm.trans (by rw [hgv pqpkSig (by simp)]; exact hbKSig)⟩
    rcases r4 with _ | ⟨opk, _ | _⟩
    · exact ⟨h4 hbody.1, hhas.symm.trans hbody.2⟩
    · exact ⟨h4 hbody.1, hhas.symm.trans hbody.2.1, hopkP.symm.trans (by rw [hgv opk (by simp)]; exact hbody.2.2)⟩
    · cases hbody
  | preKeySend =>
    rw [hlay] at hbody hlay_safe; obtain ⟨_, _, _, pre0, spk0, kpk0, _, hids0, hreenc⟩ := hlay_safe
    rcases hts : v.terms with _ | ⟨ek, _ | ⟨ct, _ | ⟨msg, _ | _⟩⟩⟩ <;> rw [hts] at hbody hgv <;> try (cases hbody; done)
    obtain ⟨_, _, _, _, hbKg_eq⟩ := hbody; refine ⟨pre0, spk0, kpk0, hids0, ?_⟩
    rw [hgv ek (by simp), hgv ct (by simp), hgv msg (by simp), pubBytes_ikA_eq cfg h,
      show (compRecordsReal cfg.interp' cfg.w).regIdA = keygenRegId cfg.ks.coinsA from hregA.symm]
    exact preKeyWireReencodeIds_sound hbKg_eq hreenc
  | preKeyRecv =>
    rw [hlay] at hbody hlay_safe; obtain ⟨evKg, ev0, rfl, rfl, hcmd, hexit, hcompat⟩ := hlay_safe
    rcases hts : v.terms with _ | ⟨ek, _ | ⟨ct, _ | ⟨msg, r3⟩⟩⟩ <;> rw [hts] at hbody <;> try (cases hbody; done)
    have hrec_of : ∀ {hRec : PreKeyRecvMatchesKeygen cfg.interp cfg.ks cfg.SN cfg.gN evKg.input [ek, ct, msg]},
        PreKeyRecvMatches cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0 (projGhost cfg)
          ev0.input [projTerm cfg ek, projTerm cfg ct, projTerm cfg msg] := fun {hRec} =>
      preKeyRecvMatches_proj h hcmd hexit hcompat
        (hs_v ek (by rw [hts]; simp)).1 (hs_v ek (by rw [hts]; simp)).2
        (hs_v ct (by rw [hts]; simp)).1 (hs_v ct (by rw [hts]; simp)).2
        (hs_v msg (by rw [hts]; simp)).1 (hs_v msg (by rw [hts]; simp)).2 hRec
    rcases r3 with _ | ⟨_, _ | _⟩
    · dsimp only [DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvOpkMatchesKeygen] at hbody
      obtain ⟨hrec, hopk⟩ := hbody; have ⟨pKg, hpKg, _, _, _, hv4, _⟩ := hrec
      exact ⟨hrec_of (hRec := hrec), opkNamed_proj hcmd hexit hcompat ⟨pKg, hpKg, hv4⟩ hopk⟩
    · dsimp only [DY.Libsignal.Composed.Refinement.Keygen.PreKeyRecvOpkMatchesKeygen] at hbody
      obtain ⟨hrec, pKg, id, hpKg, hid, h1, hnB, _⟩ := hbody; have ⟨pKg', hpKg', _, _, _, hv4, _⟩ := hrec
      exact ⟨hrec_of (hRec := hrec), opkNamed_proj hcmd hexit hcompat ⟨pKg', hpKg', hv4⟩ ⟨pKg, hpKg, id, hid, h1, hnB⟩⟩
    · cases hbody
  | preKeyInner eks =>
    rw [hlay] at hbody hlay_safe; obtain ⟨heks_safe, hp_compat⟩ := hlay_safe
    obtain ⟨t, pKg, ht, hpKg, hv4, hikA, ⟨ek, hek_mem, hbk⟩, hmsg⟩ := hbody
    obtain ⟨p0, hp0, hv0, hik0, hbk0, hmsg0⟩ := hp_compat pKg hpKg; have hsek := heks_safe ek hek_mem
    refine ⟨projTerm cfg t, p0, by rw [ht]; rfl, hp0, hv0.trans hv4,
      by rw [hik0, show pubBytes cfg.interp' (DY.Libsignal.Composed.Refinement.secretBytes (compRecordsReal cfg.interp' cfg.w) 0) =
           pubBytes cfg.interp (keygenIkSec cfg.ks.coinsA) from pubBytes_ikA_eq cfg h]; exact hikA,
      ⟨projTerm cfg ek, List.mem_map.mpr ⟨ek, hek_mem, rfl⟩, by rw [hbk0, gamma_projTerm cfg h ek hsek.1 hsek.2]; exact hbk⟩,
      by rw [hmsg0, hgv t (by rw [ht]; simp)]; exact hmsg⟩
  | fresh _ => rw [hlay] at hbody hlay_safe; subst hlay_safe; exact hbody
  | kyberCoin _ =>
    rw [hlay] at hbody hlay_safe; subst hlay_safe; obtain ⟨hlen, t, ht, htlen, hhd⟩ := hbody
    have hg := hgv t (by rw [ht]; simp)
    exact ⟨hlen, projTerm cfg t, by rw [ht]; rfl, by rw [hg]; exact htlen, by rw [hg]; exact hhd⟩
  | unconstrained => trivial
  | leakPq _ => rw [hlay] at hlay_safe; cases hlay_safe

private theorem faithful_wire_mac_proj {cfg : ProjCfg} {trN tr0 : ExecTrace} {t : DY.Bytes}
    {msg : TRSignalMsg} (h : ProjHyps cfg) (ht_safe : TermSafe cfg trN tr0 t) (ht_depth : termDepth t ≤ cfg.M)
    (hp : parseTrSignalMsg t = some msg)
    (hmac : ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)) :
    gamma cfg.interp' cfg.S0 (projGhost cfg) (projTRSignalMsg cfg msg).wire = gamma cfg.interp cfg.SN cfg.gN msg.wire ∧
    gamma cfg.interp' cfg.S0 (projGhost cfg) (projTRSignalMsg cfg msg).mac = gamma cfg.interp cfg.SN cfg.gN msg.mac ∧
    spqrHeaded (projTRSignalMsg cfg msg).mac = false ∧
    gamma cfg.interp' cfg.S0 (projGhost cfg) (projTRSignalMsg cfg msg).ciphertext = gamma cfg.interp cfg.SN cfg.gN msg.ciphertext ∧
    gamma cfg.interp' cfg.S0 (projGhost cfg) (projTRSignalMsg cfg msg).ratchetKey = gamma cfg.interp cfg.SN cfg.gN msg.ratchetKey ∧
    gamma cfg.interp' cfg.S0 (projGhost cfg) (projTRSignalMsg cfg msg).pqRatchet = gamma cfg.interp cfg.SN cfg.gN msg.pqRatchet := by
  have hsub_s := termSafe_parseTrSignalMsg cfg hp ht_safe
  have hsub_d := parseTrSignalMsg_termDepth_lt hp
  obtain ⟨a, b, hmac_eq⟩ := hmac
  exact ⟨gamma_projTerm cfg h msg.wire hsub_s.1.1 (by omega),
    gamma_projTerm cfg h msg.mac hsub_s.2.1.1 (by omega),
    by dsimp only [projTRSignalMsg]; rw [hmac_eq, projTerm_trunc, projTerm_kdf]; exact spqrHeaded_trunc8_kdf _ _,
    gamma_projTerm cfg h msg.ciphertext hsub_s.2.2.2.1.1 (by omega),
    gamma_projTerm cfg h msg.ratchetKey hsub_s.2.2.1.1 (by omega),
    gamma_projTerm cfg h msg.pqRatchet hsub_s.2.2.2.2.1 (by omega)⟩

private theorem recvRep_proj {cfg : ProjCfg} {trN tr0 : ExecTrace} {t : DY.Bytes}
    {msg : TRSignalMsg} {body : HwBytes} (h : ProjHyps cfg) (hr : TraceRel cfg trN tr0)
    (ht_safe : TermSafe cfg trN tr0 t) (ht_depth : termDepth t ≤ cfg.M)
    (hp : parseTrSignalMsg t = some msg) (hp0 : parseTrSignalMsg (projTerm cfg t) = some (projTRSignalMsg cfg msg))
    (hmac : ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b))
    (hrep : t ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg cfg.interp cfg.SN cfg.gN trN body) :
    projTerm cfg t ∈ recvRepresentationsOn cfg.interp' cfg.S0 (projGhost cfg) tr0 body := by
  obtain ⟨hkn, hgam, _, hfaith⟩ := hrep; have hf := hfaith msg hp
  have ⟨hw, hm, hsp, hct, hrk, hpq⟩ := faithful_wire_mac_proj h ht_safe ht_depth hp hmac
  refine ⟨(traceRel_attackerKnows_fwd hr hkn).2.2.2.2,
    (gamma_projTerm cfg h t ht_safe.1 ht_depth).trans hgam, by rw [hp0]; rfl, fun msg0 hmsg0 => ?_⟩
  have := Option.some.inj (hmsg0.symm.trans hp0); subst this
  refine ⟨hw.trans hf.1, hm.trans hf.2.1, hsp, fun m hm' => ?_⟩
  have hdec := hf.2.2.2 m hm'
  exact ⟨hct.trans hdec.1, hrk.trans hdec.2.1, hpq.trans hdec.2.2.1, hdec.2.2.2.1, hdec.2.2.2.2⟩

private theorem pathFaithfulAt_proj {cfg : ProjCfg} {trN tr0 : ExecTrace} {s : Step}
    {evKg ev0 : RunEvent} {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds}
    {bobBk : Option HwBytes}
    (h : ProjHyps cfg) (hr : TraceRel cfg trN tr0) (hd : TraceDepthLe cfg.M trN)
    (hfits : FitsCmdKg s evKg.cmd) (hexit : ∃ out, evKg.exit = some (0, out))
    (hcompat : checkRunEventCompat cfg.w idsKg ids0 evKg ev0 = true)
    (hbob_v4 : match s with | .bobStart .. => ∃ p, parsePreKeyWire evKg.input = some p ∧ p.version = 4 | _ => True)
    (hpf : PathFaithfulAtKg cfg.interp cfg.ks cfg.SN cfg.gN trN bobBk s evKg.input) :
    PathFaithfulAt cfg.interp' cfg.S0 (projGhost cfg) tr0 (projStep cfg s) ev0.input := by
  have hek_gam : ∀ ek ∈ bobDoneBaseKeysKg trN,
      gamma cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg ek) = gamma cfg.interp cfg.SN cfg.gN ek := by
    intro ek hek; obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hek
    cases hev : trN.getEventAt PQXDHEvent i with
    | none => rw [hev] at hi; cases hi
    | some ev =>
      rw [hev] at hi; cases ev <;> try (cases hi; done)
      rename_i ek' _ _; injection hi with heq; subst ek'
      have hi_ok : i < baseLen cfg.w.withOpk ∨ baseTotal cfg.w.withOpk ≤ i := by
        by_cases hlt : i < baseLen cfg.w.withOpk
        · exact Or.inl hlt
        · by_cases hlt2 : i < baseTotal cfg.w.withOpk
          · rcases (hr.pqEv_mid i (Nat.not_lt.mp hlt) hlt2).2 _ hev with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
          · exact Or.inr (Nat.not_lt.mp hlt2)
      exact gamma_projTerm cfg h ek (hr.pqEv_safe i _ hev hi_ok).2.2.2.2.2.1.1
        (Nat.le_trans (le_listMax (by simp)) (hd.2.2.2.1 i _ hev))
  have hknown_iff : ∀ bk : HwBytes,
      (∃ ek' ∈ bobDoneBaseKeys tr0, ecKey (gamma cfg.interp' cfg.S0 (projGhost cfg) ek') = bk) ↔
      (∃ ek ∈ bobDoneBaseKeysKg trN, ecKey (gamma cfg.interp cfg.SN cfg.gN ek) = bk) := by
    intro bk; rw [(traceRel_bobDoneBaseKeys hr).1]
    exact ⟨fun ⟨_, hek', hbk⟩ => let ⟨ek, hek, h'⟩ := List.mem_map.mp hek'; ⟨ek, hek, by rw [← hek_gam ek hek, h']; exact hbk⟩,
      fun ⟨ek, hek, hbk⟩ => ⟨projTerm cfg ek, List.mem_map.mpr ⟨ek, hek, rfl⟩, by rw [hek_gam ek hek]; exact hbk⟩⟩
  intro p0 hp0
  cases s with
  | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
    dsimp only [projStep]; cases hce : evKg.cmd <;> (try rw [hce] at hfits; try cases hfits)
    obtain ⟨pKg, hpKg, hbk, _, _⟩ := checkRunEventCompat_recv_p0 hce hcompat hp0
    rw [← hbk]; exact (hknown_iff _).mpr (hpf pKg hpKg).2
  | bobStart _ _ _ _ _ _ _ =>
    dsimp only [projStep]; cases hce : evKg.cmd <;> (try rw [hce] at hfits; try cases hfits)
    obtain ⟨pKg, hpKg, hbk, _, hkid⟩ := checkRunEventCompat_recv_p0 hce hcompat hp0
    obtain ⟨pKg', hpKg', hv4'⟩ := hbob_v4
    have hfresh := (hpf pKg hpKg).2.1
    simp only [DY.Libsignal.Composed.Refinement.Keygen.FreshKyberPreKeyOnKg,
      hkid hexit ((Option.some.inj (hpKg.symm.trans hpKg')) ▸ hv4'), ↓reduceIte,
      (traceRel_bobDoneBaseKeys hr).2] at hfresh
    intro hkn; obtain ⟨ek, hek, heq_ek⟩ := (hknown_iff _).mp hkn
    exact hfresh ek hek (by rw [hbk]; exact heq_ek.symm)
  | _ => simp [projStep]

private theorem parsePreKeyWire_whisper_none (body : HwBytes) :
    parsePreKeyWire (wireWhisperTag :: body) = none := rfl

private theorem readsFaithfully_proj {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {inp : VisEntry} {evKg ev0 : RunEvent}
    {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds}
    (h : ProjHyps cfg) (hr : TraceRel cfg trN tr0)
    (hcmd : ∀ peer, evKg.cmd = .recv peer → (∃ out, evKg.exit = some (0, out)))
    (hcompat : checkRunEventCompat cfg.w idsKg ids0 evKg ev0 = true)
    (hrec_cmd : (inp.layout = .whisper ∨ (∃ eks, inp.layout = .preKeyInner eks) ∨
      inp.layout = .preKeyRecv) → ∃ peer, evKg.cmd = .recv peer)
    (hs_inp : ∀ t ∈ inp.terms, inp.layout ≠ .single → TermSafe cfg trN tr0 t ∧ termDepth t ≤ cfg.M)
    (hbme_inp : BytesMatchEntryKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN
      cfg.gN (inputKindKg evKg) evKg.input inp)
    (hmac_inp :
      (match inp.layout, inp.terms with
       | .whisper, [t] | .preKeyInner _, [t] | .preKeyRecv, _ :: _ :: t :: _ =>
           ∃ msg, parseTrSignalMsg t = some msg ∧
             parseTrSignalMsg (projTerm cfg t) = some (projTRSignalMsg cfg msg) ∧
             ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)
       | _, _ => True))
    (hrf : ReadsFaithfullyKeygen cfg.interp cfg.ks cfg.SN cfg.gN trN inp evKg.input) :
    ReadsFaithfully cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0 (projGhost cfg)
      tr0 (projVisEntry cfg inp) ev0.input := by
  unfold ReadsFaithfully; dsimp only [projVisEntry, projVisLayout]
  cases hlay : inp.layout with
  | whisper =>
    rcases hts : inp.terms with _ | ⟨t, _ | _⟩ <;> try trivial
    rcases h0 : ev0.input with _ | ⟨b0, body0⟩; · trivial
    obtain ⟨peer, hce⟩ := hrec_cmd (Or.inl hlay)
    unfold BytesMatchEntryKeygen at hbme_inp; unfold ReadsFaithfullyKeygen at hrf
    rw [hlay, hts] at hbme_inp hmac_inp hrf
    obtain ⟨t', ht', hevKg_eq⟩ := hbme_inp.2; injection ht' with ht''; subst ht''
    have hinp_eq : evKg.input = ev0.input := by
      by_contra hne; unfold checkRunEventCompat at hcompat; rw [hce] at hcompat
      simp only [hne, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcompat
      rw [hevKg_eq, parsePreKeyWire_whisper_none] at hcompat; cases hcompat.2.2
    rw [hinp_eq, h0] at hrf; obtain ⟨msg, hp, hp0, hmac⟩ := hmac_inp
    have hst := hs_inp t (by rw [hts]; simp) (by rw [hlay]; decide)
    exact recvRep_proj h hr hst.1 hst.2 hp hp0 hmac hrf
  | preKeyInner eks =>
    rcases hts : inp.terms with _ | ⟨t, _ | _⟩ <;> try trivial
    intro p0 hp0; obtain ⟨peer, hce⟩ := hrec_cmd (Or.inr (Or.inl ⟨eks, hlay⟩))
    unfold ReadsFaithfullyKeygen at hrf; rw [hlay, hts] at hmac_inp hrf
    obtain ⟨msg, hp, hp0_tr, hmac⟩ := hmac_inp
    have hst := hs_inp t (by rw [hts]; simp) (by rw [hlay]; intro hc; cases hc)
    obtain ⟨pKg, hpKg, _, hmsg_eq, _⟩ := checkRunEventCompat_recv_p0 hce hcompat hp0
    rw [← hmsg_eq]; exact recvRep_proj h hr hst.1 hst.2 hp hp0_tr hmac (hrf pKg hpKg)
  | preKeyRecv =>
    rcases hts : inp.terms with _ | ⟨ek, _ | ⟨ct, _ | ⟨t, _⟩⟩⟩ <;> try trivial
    obtain ⟨peer, hce⟩ := hrec_cmd (Or.inr (Or.inr hlay)); obtain ⟨out, hex⟩ := hcmd peer hce
    unfold ReadsFaithfullyKeygen at hrf; rw [hlay, hts] at hmac_inp hrf
    obtain ⟨hek_kn, hct_kn, ht_kn, hrec, pKg, hpKg, pm, hpm, hfaith⟩ := hrf
    obtain ⟨msg, hp, hp0_tr, hmac⟩ := hmac_inp
    have := Option.some.inj (hpm.symm.trans hp); subst pm
    have hsek := hs_inp ek (by rw [hts]; simp) (by rw [hlay]; intro hc; cases hc)
    have hsct := hs_inp ct (by rw [hts]; simp) (by rw [hlay]; intro hc; cases hc)
    have hst := hs_inp t (by rw [hts]; simp) (by rw [hlay]; intro hc; cases hc)
    have ⟨hw, hm, hsp, hct, hrk, hpq⟩ := faithful_wire_mac_proj h hst.1 hst.2 hp hmac
    obtain ⟨p0, hp0, _, _, hmsg0, _, _, hinner0, _⟩ := checkRunEventCompat_recv_pKg hce hcompat hpKg
    refine ⟨(traceRel_attackerKnows_fwd hr hek_kn).2.2.2.2,
      (traceRel_attackerKnows_fwd hr hct_kn).2.2.2.2, (traceRel_attackerKnows_fwd hr ht_kn).2.2.2.2,
      preKeyRecvMatches_proj h ⟨peer, hce⟩ ⟨out, hex⟩ hcompat hsek.1.1 hsek.2 hsct.1.1 hsct.2 hst.1.1 hst.2 hrec,
      p0, hp0, projTRSignalMsg cfg msg, hp0_tr,
      by rw [← hmsg0]; exact hw.trans hfaith.1, by rw [← hmsg0]; exact hm.trans hfaith.2.1, hsp, ?_⟩
    rw [← hinner0]
    exact ⟨hct.trans hfaith.2.2.2.1, hrk.trans hfaith.2.2.2.2.1, hpq.trans hfaith.2.2.2.2.2.1,
      hfaith.2.2.2.2.2.2.1, hfaith.2.2.2.2.2.2.2⟩
  | _ => trivial

/-! ## 3. `stepView` Safety, `RunMatches` / `EnvMatches` Projection -/

private theorem mem_newIndices_ge {tr tr' : ExecTrace} {i : Nat} (hi : i ∈ newIndices tr tr') :
    tr.length ≤ i := by unfold newIndices at hi; rw [List.mem_range'] at hi; omega

private theorem mem_newRandoms_randTerm {tr tr' : ExecTrace} {t : DY.Bytes} {sz : Nat}
    (hm : (t, sz) ∈ newRandoms tr tr') :
    ∃ i, tr.length ≤ i ∧ t = randTerm i sz := by
  obtain ⟨i, hi, he⟩ := List.mem_filterMap.mp hm
  cases hat : (tr'.at? i : Option DY.Random.ExecEntryT) with
  | none => rw [hat] at he; cases he
  | some e =>
    rw [hat] at he; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    exact ⟨i, mem_newIndices_ge hi, by rw [← he.1, ← he.2]⟩

private theorem bobOpkPk_safe {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) {b : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles}
    {opk : DY.Bytes} (hopk : bobOpkPk b kh trN = some opk) : TermSafe cfg trN tr0 opk := by
  unfold bobOpkPk at hopk
  cases hkh : kh.opk <;> rw [hkh] at hopk <;> try (cases hopk; done)
  simp only [Option.bind_some] at hopk
  cases hgk : ((DY.Libsignal.PQXDH.getKey b _ .oneTimePrekey).run trN).1 <;> rw [hgk] at hopk <;> try (cases hopk; done)
  injection hopk with hopk'; subst hopk'
  have hst := (getKey_run_cases b _ .oneTimePrekey trN).2 _ hgk
  rcases hr.pqSt_trN _ _ hst with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ |
    ⟨hw, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> (try cases heq)
  have h22 := termSafe_randTerm_22 cfg trN tr0 hw; exact termSafe_dhPk cfg h22.1 h22.2.2.1

/-- Every term inside `stepView s trN wrapped` (for a succeeding step `s`) is `TermSafe` on the
post-step traces, every `.preKeyInner` base key is `SafeTerm`, and every `.rng` entry has layout
`.single` or `.kyberCoin` and terms of the form `randTerm ts n` with `baseTotal ≤ ts`. -/
theorem stepView_terms_safe {cfg : ProjCfg} {trN tr0 : ExecTrace} {s : Step}
    (wrapped : Bool) (hr : TraceRel cfg trN tr0)
    (hr' : TraceRel cfg (s.next trN) ((projStep cfg s).next tr0)) (hokN : s.ok trN = true) :
    ∀ v ∈ stepView s trN wrapped,
      (∀ t ∈ v.terms, TermSafe cfg (s.next trN) ((projStep cfg s).next tr0) t) ∧
      (∀ eks, v.layout = .preKeyInner eks → ∀ ek ∈ eks, SafeTerm cfg ek) ∧
      (v.kind = .rng → (v.layout = .single ∨ ∃ j, v.layout = .kyberCoin j) ∧
        ∀ t ∈ v.terms, ∃ ts n, t = randTerm ts n ∧ baseTotal cfg.w.withOpk ≤ ts) := by
  let trN' := s.next trN; let tr0' := (projStep cfg s).next tr0
  have hmono : ∀ t, TermSafe cfg trN tr0 t → TermSafe cfg trN' tr0' t :=
    fun t ht => termSafe_mono cfg (step_le_next s trN) (step_le_next (projStep cfg s) tr0) ht
  have hrec_safe : ∀ hs t, t ∈ received trN hs → TermSafe cfg trN' tr0' t := fun hs t ht => by
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp ht
    exact hmono t (termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr hi))
  have hrnd_info : ∀ t, (∃ sz, (t, sz) ∈ newRandoms trN trN') →
      TermSafe cfg trN' tr0' t ∧ ∃ ts n, t = randTerm ts n ∧ baseTotal cfg.w.withOpk ≤ ts := by
    rintro t ⟨sz, hm⟩; obtain ⟨i, hi, rfl⟩ := mem_newRandoms_randTerm hm
    have hge := Nat.le_trans hr.base_le hi; exact ⟨termSafe_randTerm_ge cfg _ _ hge, i, sz, rfl, hge⟩
  have hpt_safe : ∀ m, receivedPlaintext trN trN' = some m → TermSafe cfg trN' tr0' m := by
    intro m hm; obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some hm
    cases hev : trN'.getEventAt TREvent i <;> rw [hev] at hi <;> try (cases hi; done)
    rename_i ev; cases ev <;> try (cases hi; done)
    injection hi with heq; subst heq; exact (hr'.trEv_safe i _ hev).2
  have hlast_safe : ∀ w, lastSent trN trN' = some w → TermSafe cfg trN' tr0' w := by
    intro w hw; unfold lastSent at hw
    by_cases hlt : trN.length < trN'.length
    · simp only [hlt, ↓reduceIte] at hw; exact termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr' hw)
    · simp only [hlt, ↓reduceIte] at hw; cases hw
  have hsh_ev_safe : ∀ {si : DY.Libsignal.TripleRatchet.SessionInfo} {ev : PQXDHEvent},
      ev ∈ sessionHandshakeEvents trN si →
      (∀ p k, ev ≠ .SignedPrekeyPublished p k) → (∀ p k, ev ≠ .PQPrekeyPublished p k) →
      StepSim.PQXDHEventSafe cfg trN tr0 ev := by
    intro si ev hev_mem hns hnp; obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hev_mem
    cases hc : trN.getEventAt ComposedEvent i <;> rw [hc] at hi <;> try (cases hi; done)
    rename_i cev; cases cev with
    | HandshakeSession s' d =>
      by_cases hs : s' = si
      · simp only [hs, ↓reduceIte] at hi
        have hd_ok : d < baseLen cfg.w.withOpk ∨ baseTotal cfg.w.withOpk ≤ d := by
          by_cases h1 : d < baseLen cfg.w.withOpk
          · exact Or.inl h1
          · by_cases h2 : d < baseTotal cfg.w.withOpk
            · rcases (hr.pqEv_mid d (Nat.not_lt.mp h1) h2).2 _ hi with ⟨_, _, hc'⟩ | ⟨_, _, hc'⟩
              · exact absurd hc' (hns _ _)
              · exact absurd hc' (hnp _ _)
            · exact Or.inr (Nat.not_lt.mp h2)
        exact hr.pqEv_safe d _ hi hd_ok
      · simp only [hs, ↓reduceIte] at hi; cases hi
  have hpend_safe : ∀ stateIdx ek ct, pendingPreKey trN stateIdx = some (ek, ct) →
      TermSafe cfg trN' tr0' ek ∧ TermSafe cfg trN' tr0' ct := by
    intro stateIdx ek ct hp; unfold pendingPreKey at hp
    cases hls : trN.getLocalStateAt TRState stateIdx <;> rw [hls] at hp <;> try (cases hp; done)
    dsimp only at hp; split at hp; · cases hp
    obtain ⟨ev, hev_mem, hev_some⟩ := List.exists_of_findSome?_eq_some hp
    cases ev <;> try (cases hev_some; done)
    injection hev_some with hp'; injection hp' with he1 he2; subst he1; subst he2
    have hs_ev := hsh_ev_safe hev_mem (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
    exact ⟨hmono _ hs_ev.2.2.2.2.2.1, hmono _ hs_ev.2.2.2.2.2.2.1⟩
  have hsbk_safe : ∀ stateIdx ek, ek ∈ sessionBaseKeys trN stateIdx → SafeTerm cfg ek := by
    intro stateIdx ek hek; unfold sessionBaseKeys at hek
    cases hls : trN.getLocalStateAt TRState stateIdx <;> rw [hls] at hek <;> try (cases hek; done)
    obtain ⟨ev, hev_mem, hev_some⟩ := List.mem_filterMap.mp hek
    cases ev <;> try (cases hev_some; done)
    injection hev_some with heq; subst heq
    exact (hsh_ev_safe hev_mem (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)).2.2.2.2.2.1.1
  let Ok (v : VisEntry) : Prop :=
    (∀ t ∈ v.terms, TermSafe cfg trN' tr0' t) ∧
    (∀ eks, v.layout = .preKeyInner eks → ∀ ek ∈ eks, SafeTerm cfg ek) ∧
    (v.kind = .rng → (v.layout = .single ∨ ∃ j, v.layout = .kyberCoin j) ∧
      ∀ t ∈ v.terms, ∃ ts n, t = randTerm ts n ∧ baseTotal cfg.w.withOpk ≤ ts)
  have hrng_ok : ∀ {t : DY.Bytes} {anc : Option Nat}, (∃ sz, (t, sz) ∈ newRandoms trN trN') →
      Ok { rngEntry t with anchor := anc } := fun {t _} hnr =>
    let hi := hrnd_info t hnr
    ⟨(fun _ ht => by simp only [rngEntry, List.mem_singleton] at ht; subst ht; exact hi.1),
     (fun _ hl => nomatch hl),
     fun _ => ⟨Or.inl rfl, fun _ ht => by simp only [rngEntry, List.mem_singleton] at ht; subst ht; exact hi.2⟩⟩
  have hpt_ok : ∀ {anc : Option Nat} {v : VisEntry},
      v ∈ ((receivedPlaintext trN trN').map (fun m => (⟨.accept, [m], .single, anc⟩ : VisEntry))).toList → Ok v := by
    intro anc v hv
    cases hpt : receivedPlaintext trN trN' <;> rw [hpt] at hv <;> try (cases hv; done)
    simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hv; subst v
    exact ⟨(fun _ ht => by simp only [List.mem_singleton] at ht; subst ht; exact hpt_safe _ hpt),
      (fun _ hl => nomatch hl), (fun hk => nomatch hk)⟩
  intro v hv; change Ok v
  simp only [stepView, hokN, ↓reduceIte, List.mem_append] at hv
  rcases hv with hv | hv
  · cases s with
    | aliceStart a b idI regB bh =>
      simp only [aliceVis, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ⟨fun t ht => hrec_safe _ t ht, (fun _ hl => nomatch hl), (fun hk => nomatch hk)⟩
      · generalize hxs : (newRandoms trN trN').map (·.1) = xs at hv
        have hrs : ∀ t ∈ xs, ∃ sz, (t, sz) ∈ newRandoms trN trN' := fun t ht => by
          rw [← hxs] at ht; obtain ⟨⟨_, sz⟩, hm, rfl⟩ := List.mem_map.mp ht; exact ⟨sz, hm⟩
        rcases xs with _ | ⟨ek, _ | ⟨ent, tail⟩⟩
        · cases hv
        · simp only [aliceDraws, List.mem_singleton] at hv; subst v; exact hrng_ok (anc := none) (hrs ek (by simp))
        · simp only [aliceDraws, List.mem_append, List.mem_cons] at hv
          rcases hv with (rfl | hv) | hv
          · exact hrng_ok (anc := none) (hrs ek (by simp))
          · unfold kyberCoinEntries at hv; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
            have hi := hrnd_info ent (hrs ent (by simp))
            exact ⟨(fun _ ht => by simp only [List.mem_singleton] at ht; subst ht; exact hi.1), (fun _ hl => nomatch hl),
              fun _ => ⟨Or.inr ⟨j, rfl⟩, fun _ ht => by simp only [List.mem_singleton] at ht; subst ht; exact hi.2⟩⟩
          · obtain ⟨dhs, hdhs, rfl⟩ := List.mem_map.mp hv
            exact hrng_ok (anc := _) (hrs dhs (by right; right; exact List.mem_of_mem_take hdhs))
    | bobStart b a kh regA mh pqI sI =>
      simp only [bobVis, List.cons_append, List.mem_cons, List.mem_append] at hv
      rcases hv with rfl | hv | hv
      · exact ⟨fun t ht => (List.mem_append.mp ht).elim (hrec_safe _ t) (fun ht => hmono _ (bobOpkPk_safe hr (Option.mem_toList.mp ht))),
          (fun _ hl => nomatch hl), (fun hk => nomatch hk)⟩
      · obtain ⟨⟨_, sz⟩, hm, rfl⟩ := List.mem_map.mp hv; exact hrng_ok (anc := none) ⟨sz, hm⟩
      · exact hpt_ok hv
    | messageEncrypt me stateIdx coinsLen pqIdx =>
      rcases List.mem_append.mp hv with hv | hv
      · cases hnr : newRandoms trN trN' with
        | nil => rw [hnr] at hv; cases hv
        | cons r0 rest =>
          rw [hnr] at hv; rcases r0 with ⟨m, sz⟩; simp only [encDraws, List.mem_cons] at hv
          rcases hv with rfl | hv
          · have hi := hrnd_info m ⟨sz, by rw [hnr]; simp⟩
            exact ⟨(fun _ ht => by simp only [List.mem_singleton] at ht; subst ht; exact hi.1),
              (fun _ hl => nomatch hl), (fun hk => nomatch hk)⟩
          · obtain ⟨⟨_, sz'⟩, hm, rfl⟩ := List.mem_map.mp hv
            exact hrng_ok (anc := none) ⟨sz', by rw [hnr]; right; exact (List.mem_filter.mp hm).1⟩
      · unfold encSendEntry at hv
        cases hls : lastSent trN trN' <;> rw [hls] at hv <;> try (cases hv; done)
        rename_i w
        cases wrapped <;> cases hp : pendingPreKey trN stateIdx <;> simp only [hp] at hv <;> try (cases hv; done)
        · simp only [List.mem_singleton] at hv; subst v
          exact ⟨(fun t ht => by simp only [List.mem_singleton] at ht; subst t; exact hlast_safe w hls),
            (fun _ hl => nomatch hl), (fun hk => nomatch hk)⟩
        · simp only [List.mem_singleton] at hv; subst v; obtain ⟨hek, hct⟩ := hpend_safe stateIdx _ _ hp
          exact ⟨(fun _ ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                                 rcases ht with rfl | rfl | rfl <;> [exact hek; exact hct; exact hlast_safe _ hls]),
            (fun _ hl => nomatch hl), (fun hk => nomatch hk)⟩
    | messageEncryptAbort _ _ => rw [messageEncryptAbort_ok_false] at hokN; cases hokN
    | messageDecrypt me stateIdx msgIdx pqIdx sI'
    | messageDecryptSkipped me stateIdx msgIdx _ pqIdx sI' =>
      simp only [decVis, List.mem_append] at hv
      rcases hv with (hv | hv) | hv
      · cases hget : trN.getMessageSentAt msgIdx with
        | none => rw [hget] at hv; cases hv
        | some b =>
          rw [hget] at hv; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hv; subst v
          exact ⟨(fun t ht => by simp only [List.mem_singleton] at ht; subst t
                                 exact hmono b (termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr hget))),
            (fun eks hl ek hek => by cases wrapped <;> simp at hl; subst hl; exact hsbk_safe stateIdx ek hek),
            (fun hk => nomatch hk)⟩
      · obtain ⟨⟨_, sz⟩, hm, rfl⟩ := List.mem_map.mp hv; exact hrng_ok (anc := none) ⟨sz, hm⟩
      · exact hpt_ok hv
    | _ => cases hv
  · unfold exposures at hv
    rcases List.mem_append.mp hv with hv1 | hv2
    · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hv1; unfold pqExposureAt at hj
      cases hev : trN'.getEventAt PQXDHEvent j <;> rw [hev] at hj <;> try (cases hj; done)
      rename_i ev; cases ev <;> dsimp only at hj <;> cases hj <;>
        exact ⟨fun _ ht => termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr' (Option.mem_toList.mp ht)),
          (fun _ hl => nomatch hl), (fun hk => nomatch hk)⟩
    · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hv2; unfold trExposureAt at hj
      cases hev : trN'.getEventAt TREvent j <;> rw [hev] at hj <;> try (cases hj; done)
      rename_i ev; cases ev <;> dsimp only at hj <;> cases hj <;>
        exact ⟨fun _ ht => termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr' (Option.mem_toList.mp ht)),
          (fun _ hl => nomatch hl), (fun hk => nomatch hk)⟩

private theorem expose_layout_leakRecord {trN : ExecTrace} {s : Step} {v : VisEntry}
    (hs : (∃ me idx kc, s = .exposeKey me idx kc) ∨ (∃ me idx, s = .exposeSpqr me idx) ∨
          (∃ idx, s = .exposeSkipped idx))
    (hvis : stepView s trN false = [v]) : v.layout = .leakRecord := by
  have hok := expose_ok_of_stepView_cons hs hvis
  rcases expose_step_cases hs with ⟨hno, _⟩ | ⟨_, ev, val, hnext, _, _⟩
  · rw [hok] at hno; cases hno
  · have hv_mem : v ∈ exposures trN (s.next trN) := by
      have hown : stepView s trN false = exposures trN (s.next trN) := by
        rcases hs with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [stepView]
      rw [← hown, hvis]; simp
    rcases List.mem_append.mp hv_mem with hv1 | hv2
    · obtain ⟨j, hj, hsome⟩ := List.mem_filterMap.mp hv1; unfold pqExposureAt at hsome
      rw [hnext, getEventAt_append_other (Ev := PQXDHEvent) _ (NetE val) rfl,
        getEventAt_append_other (Ev := PQXDHEvent) _ (TREvE ev) rfl, getEventAt_eq_map,
        at?_of_ge (mem_newIndices_ge hj)] at hsome; cases hsome
    · obtain ⟨j, _, hsome⟩ := List.mem_filterMap.mp hv2; unfold trExposureAt at hsome
      cases hev : (s.next trN).getEventAt TREvent j <;> rw [hev] at hsome <;> try (cases hsome; done)
      rename_i ev'; cases ev' <;> dsimp only at hsome <;> first | (cases hsome; done) | (cases hsome; rfl)

/-- Projects a single `RunMatchesKeygen` step (together with `StepsWF` and `TraceRel`) onto legacy
`RunMatches`, also returning the `.send` `parseTrSignalMsg` witness needed for `GhostWF`. -/
theorem runMatches_proj {cfg : ProjCfg} {trN tr0 : ExecTrace} {s : Step}
    {evKg ev0 : RunEvent} {vis : List VisEntry}
    {idsKg : Option BundlePreKeyIdsKg} {ids0 : Option BundlePreKeyIds} {bobBk : Option HwBytes}
    (h : ProjHyps cfg) (hM4 : 4 ≤ cfg.M)
    (hA : cfg.ks.alice = "alice") (hB : cfg.ks.bob = "bob")
    (hregA : keygenRegId cfg.ks.coinsA = cfg.w.regIdA)
    (hr : TraceRel cfg trN tr0) (hpre : s.PreCond trN) (hloc : s.LocalOk trN)
    (hd_next : TraceDepthLe cfg.M (s.next trN)) (hvis_dep : VisDepthOk cfg.M vis)
    (hRun : RunMatchesKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN cfg.gN
      trN s evKg vis idsKg bobBk)
    (hcompat : checkRunEventCompat cfg.w idsKg ids0 evKg ev0 = true) :
    (projStep cfg s).PreCond tr0 ∧ (projStep cfg s).LocalOk tr0 ∧ (projStep cfg s).ok tr0 = true ∧
    TraceRel cfg (s.next trN) ((projStep cfg s).next tr0) ∧
    RunMatches cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0 (projGhost cfg)
      tr0 (projStep cfg s) ev0 (vis.map (projVisEntry cfg)) ids0 ∧
    RngMeta cfg vis ∧ SendMeta cfg vis := by
  have hd_trN : TraceDepthLe cfg.M trN := traceDepthLe_of_le (step_le_next s trN) hd_next
  obtain ⟨hcls, hpty, hfits, hpeer, hok, hexit, hvis, inp, drs, outs, hv_eq,
    hbme_inp, hdraws, houts, hrf, hpf⟩ := hRun
  have hcomp_hdr : evKg.party = ev0.party ∧ evKg.cmd = ev0.cmd ∧ evKg.coins = ev0.coins := by
    have hc := hcompat; unfold checkRunEventCompat at hc
    simp only [Bool.and_eq_true, beq_iff_eq, cmdEq_eq_true_iff] at hc; exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2⟩
  have hstep_sim :
      (projStep cfg s).PreCond tr0 ∧ (projStep cfg s).LocalOk tr0 ∧ (projStep cfg s).ok tr0 = true ∧
      TraceRel cfg (s.next trN) ((projStep cfg s).next tr0) ∧
      stepView (projStep cfg s) tr0 (runWrappedKg evKg) = vis.map (projVisEntry cfg) ∧
      (match s with
       | .aliceStart .. => inp.layout = .bundle
       | .bobStart .. => inp.layout = .preKeyRecv ∧ (∃ p, parsePreKeyWire evKg.input = some p ∧ p.version = 4)
       | .messageEncrypt .. => inp.layout = .single
       | .messageDecrypt _ sI .. | .messageDecryptSkipped _ sI .. =>
           inp.layout = if runWrappedKg evKg then .preKeyInner (sessionBaseKeys trN sI) else .whisper
       | _ => False) ∧
      (∀ t ∈ inp.terms, inp.layout ≠ .single → TermSafe cfg trN tr0 t) ∧
      (match inp.layout, inp.terms with
       | .whisper, [t] | .preKeyInner _, [t] | .preKeyRecv, _ :: _ :: t :: _ =>
           ∃ msg, parseTrSignalMsg t = some msg ∧
             parseTrSignalMsg (projTerm cfg t) = some (projTRSignalMsg cfg msg) ∧
             ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)
       | _, _ => True) ∧
      SendMeta cfg vis ∧
      (∀ v ∈ outs, v.kind = .send → v.layout = .preKeySend ∨ v.layout = .whisper) ∧
      (∀ v ∈ outs, v.kind = .accept → v.layout = .single) := by
    have hRun_full : RunMatchesKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN cfg.gN
        trN s evKg vis idsKg bobBk :=
      ⟨hcls, hpty, hfits, hpeer, hok, hexit, hvis, inp, drs, outs, hv_eq, hbme_inp, hdraws, houts, hrf, hpf⟩
    have houts_mem' : ∀ v ∈ outs, v ∈ stepView s trN (runWrappedKg evKg) :=
      fun v hv => by rw [← hvis, hv_eq]; right; exact List.mem_append_right _ hv
    have hrecv_kinds_of : ∀ {trN' : ExecTrace} {hd : VisEntry} {anc : Option Nat}, hd.kind = .recv →
        (∀ v' ∈ vis, v' ∈ hd :: ((newRandoms trN trN').map (fun r : DY.Bytes × Nat => rngEntry r.1) ++
          ((receivedPlaintext trN trN').map (fun m => (⟨.accept, [m], .single, anc⟩ : VisEntry))).toList) ++
          exposures trN trN') →
        ∀ v' ∈ vis, v'.kind ≠ .send ∧ (v'.kind = .accept → v'.layout = .single) := by
      intro trN' hd anc hkd hmem v' hv'
      have h' := hmem v' hv'; simp only [List.cons_append, List.mem_append, List.mem_cons] at h'
      rcases h' with rfl | ((h' | h') | h')
      · rw [hkd]; exact ⟨(fun hc => nomatch hc), (fun hk => nomatch hk)⟩
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h'; exact ⟨(fun hc => nomatch hc), (fun hk => nomatch hk)⟩
      · cases hpt : receivedPlaintext trN trN' <;> rw [hpt] at h' <;> try (cases h'; done)
        simp at h'; subst v'; exact ⟨(fun hc => nomatch hc), fun _ => rfl⟩
      · rw [exposures_kind_leak h']; exact ⟨(fun hc => nomatch hc), (fun hk => nomatch hk)⟩
    cases s with
    | aliceStart a b idI regB bh =>
      obtain ⟨hpre0, hloc0, hok0, hr', hal⟩ :=
        sim_aliceStart hr h.hNe hpeer hok (aliceStart_not_ot_of_compat h hr hRun_full hcompat) hd_next
      have hsv := stepView_projStep (runWrappedKg evKg) (by omega) hr hd_trN hr' hok hok0
        (fun _ _ _ _ _ heq => by injection heq with _ _ _ _ hbh; subst hbh; exact hal)
        (fun _ _ _ _ _ _ _ hc => nomatch hc) (fun _ _ _ _ _ hc => nomatch hc) (fun _ _ _ _ _ _ hc => nomatch hc)
      rw [← hvis] at hsv
      have hinp_eq : inp = ⟨.recv, received trN ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList), .bundle, none⟩ := by
        rw [hv_eq] at hvis; simp only [stepView, hok, ↓reduceIte, aliceVis, List.cons_append] at hvis; injection hvis
      have hnot_sa : ∀ v' ∈ stepView (.aliceStart a b idI regB bh) trN (runWrappedKg evKg), v'.kind ≠ .send ∧ v'.kind ≠ .accept := by
        intro v' hv'; simp only [stepView, hok, ↓reduceIte, aliceVis, List.mem_append, List.mem_cons] at hv'
        rcases hv' with (rfl | hv') | hv'
        · exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩
        · generalize (newRandoms trN _).map (·.1) = xs at hv'
          rcases xs with _ | ⟨ek, _ | ⟨ent, tail⟩⟩
          · cases hv'
          · simp only [aliceDraws, List.mem_singleton] at hv'; subst v'; exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩
          · simp only [aliceDraws, List.mem_append, List.mem_cons] at hv'
            rcases hv' with (rfl | hv') | hv'
            · exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv'; exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv'; exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩
        · rw [exposures_kind_leak hv']; exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩
      refine ⟨hpre0, hloc0, hok0, hr', hsv, by rw [hinp_eq], ?_, by rw [hinp_eq]; trivial,
        fun v hv hks => absurd hks (hnot_sa v (hvis ▸ hv)).1,
        fun v hv hks => absurd hks (hnot_sa v (houts_mem' v hv)).1,
        fun v hv hka => absurd hka (hnot_sa v (houts_mem' v hv)).2⟩
      intro t ht _; rw [hinp_eq] at ht; obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp ht
      exact termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr hi)
    | bobStart b a kh regA mh pqI sI =>
      have hinp_eq : inp = ⟨.recv, received trN [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh trN).toList, .preKeyRecv, none⟩ := by
        rw [hv_eq] at hvis; simp only [stepView, hok, ↓reduceIte, bobVis, List.cons_append] at hvis; injection hvis
      have hp_ex := preKeyRecv_bme_has_v4 (hinp_eq ▸ hbme_inp)
      have hb_eq : b = cfg.ks.bob := by
        cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits)
        obtain ⟨p, hp, hv4⟩ := hp_ex; obtain ⟨_, _, _, _, _, _, _, _, hv4c⟩ := checkRunEventCompat_recv_pKg hcmd hcompat hp
        rw [Option.some.inj hpty, (hv4c hexit hv4).1, hB]
      have hpqLr := (run_getKey_of (hb_eq ▸ bobStart_lr_of_compat hB hRun_full hcompat)).1
      obtain ⟨hpre0, hloc0, hok0, hr', hbob, rawMsg, msg, hmsg_net, hp_msg, hp0_msg, hmac_msg⟩ :=
        sim_bobStart (by omega) hr h.hNe hb_eq hpqLr hok hd_next
      have hsv := stepView_projStep (runWrappedKg evKg) (by omega) hr hd_trN hr' hok hok0
        (fun _ _ _ _ _ hc => nomatch hc)
        (fun _ _ _ _ _ _ _ heq => by injection heq with _ _ _ _ hmh _ _; subst hmh; exact hbob)
        (fun _ _ _ _ _ hc => nomatch hc) (fun _ _ _ _ _ _ hc => nomatch hc)
      rw [← hvis] at hsv
      have ⟨ek, hek⟩ := Option.isSome_iff_exists.mp (hbob mh.ek (by simp))
      have ⟨ct, hct⟩ := Option.isSome_iff_exists.mp (hbob mh.ct (by simp))
      have hrec3 : received trN [mh.ek, mh.ct, mh.msg] = [ek, ct, rawMsg] := by simp [received, hek, hct, hmsg_net]
      have hbob_kinds := hrecv_kinds_of (hd := ⟨.recv, received trN [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh trN).toList, .preKeyRecv, none⟩)
        rfl (fun v' hv' => by rw [hvis] at hv'; simpa only [stepView, hok, ↓reduceIte, bobVis, List.cons_append] using hv')
      refine ⟨hpre0, hloc0, hok0, hr', hsv, ⟨by rw [hinp_eq], hp_ex⟩, ?_,
        by rw [hinp_eq, hrec3]; exact ⟨msg, hp_msg, hp0_msg, hmac_msg⟩,
        fun v hv hks => absurd hks (hbob_kinds v hv).1,
        fun v hv hks => absurd hks (hbob_kinds v (hvis.symm ▸ houts_mem' v hv)).1,
        fun v hv hka => (hbob_kinds v (hvis.symm ▸ houts_mem' v hv)).2 hka⟩
      intro t ht _; rw [hinp_eq] at ht
      exact (List.mem_append.mp ht).elim
        (fun ht => let ⟨_, _, hi⟩ := List.mem_filterMap.mp ht; termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr hi))
        (fun ht => bobOpkPk_safe hr (Option.mem_toList.mp ht))
    | messageEncrypt me stateIdx coinsLen pqIdx =>
      obtain ⟨hpre0, hloc0, hok0, hr', wire, mac, pm, hlast, hpm, hpm0, hpmw, hsw, hdw⟩ :=
        sim_messageEncrypt hr hpre hloc hok hd_next
      have hsv := stepView_projStep (runWrappedKg evKg) (by omega) hr hd_trN hr' hok hok0
        (fun _ _ _ _ _ hc => nomatch hc) (fun _ _ _ _ _ _ _ hc => nomatch hc)
        (fun _ _ _ _ _ hc => nomatch hc) (fun _ _ _ _ _ _ hc => nomatch hc)
      rw [← hvis] at hsv
      have hv_send_shape : ∀ v ∈ stepView (.messageEncrypt me stateIdx coinsLen pqIdx) trN (runWrappedKg evKg),
          (v.kind = .send → v ∈ encSendEntry trN ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN)
            stateIdx (runWrappedKg evKg)) ∧ v.kind ≠ .accept := by
        intro v hv; simp only [stepView, hok, ↓reduceIte, List.mem_append] at hv
        rcases hv with (h1 | h2) | h3
        · cases hnr : newRandoms trN _ with
          | nil => rw [hnr] at h1; cases h1
          | cons r0 rest =>
            rw [hnr] at h1; cases r0; simp only [encDraws, List.mem_cons] at h1
            rcases h1 with rfl | h1
            · exact ⟨(fun hk => nomatch hk), (fun hc => nomatch hc)⟩
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; exact ⟨(fun hk => nomatch hk), (fun hc => nomatch hc)⟩
        · refine ⟨fun _ => h2, ?_⟩; unfold encSendEntry at h2; rw [hlast] at h2
          cases hw : runWrappedKg evKg <;> cases hp : pendingPreKey trN stateIdx <;> simp only [hw, hp] at h2 <;>
            first | (cases h2; done) | (simp only [List.mem_singleton] at h2; subst v; intro hc; cases hc)
        · rw [exposures_kind_leak h3]; exact ⟨(fun h' => nomatch h'), (fun hc => nomatch hc)⟩
      have hinp_lay : inp.layout = .single := by
        rw [hv_eq] at hvis; simp only [stepView, hok, ↓reduceIte] at hvis
        cases hnr : newRandoms trN _ with
        | nil =>
          have hkpt : inp.kind = .pt := by
            have := hbme_inp.1; cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits)
            unfold inputKindKg at this; rw [hcmd] at this; exact this.symm
          rw [hnr] at hvis; simp only [encDraws, List.nil_append] at hvis
          have hmem : inp ∈ encSendEntry trN ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN)
              stateIdx (runWrappedKg evKg) ++ exposures trN ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN) := by
            rw [← hvis]; simp
          rcases List.mem_append.mp hmem with h1 | h2
          · unfold encSendEntry at h1; rw [hlast] at h1
            cases hw : runWrappedKg evKg <;> cases hp : pendingPreKey trN stateIdx <;> simp only [hw, hp] at h1 <;>
              first | (cases h1; done) | (simp only [List.mem_singleton] at h1; subst inp; cases hkpt)
          · rw [exposures_kind_leak h2] at hkpt; cases hkpt
        | cons r0 _ => rw [hnr] at hvis; cases r0; simp only [encDraws, List.cons_append] at hvis; injection hvis with hi _; rw [hi]
      refine ⟨hpre0, hloc0, hok0, hr', hsv, hinp_lay, fun _ _ hne => absurd hinp_lay hne, by rw [hinp_lay]; trivial, ?_, ?_,
        fun v hv hka => absurd hka (hv_send_shape v (houts_mem' v hv)).2⟩
      · intro v hv hks; have hv_enc := (hv_send_shape v (hvis ▸ hv)).1 hks
        unfold encSendEntry at hv_enc; rw [hlast] at hv_enc
        cases hw : runWrappedKg evKg <;> cases hp : pendingPreKey trN stateIdx <;>
          simp only [hw, hp] at hv_enc <;> try (cases hv_enc; done)
        · simp only [List.mem_singleton] at hv_enc; subst v
          exact ⟨(fun hl => nomatch hl), fun _ msg hmsg => by injection hmsg with hm; subst msg; exact ⟨pm, hpm, hpm0, hpmw ▸ hsw, hpmw ▸ hdw⟩⟩
        · simp only [List.mem_singleton] at hv_enc; subst v
          exact ⟨fun _ ek ct msg hts => by
              injection hts with _ hts1; injection hts1 with _ hts2; injection hts2 with hm; subst msg
              exact ⟨pm, hpm, hpm0, hpmw ▸ hsw, hpmw ▸ hdw⟩,
            (fun hl => nomatch hl)⟩
      · intro v hv hks; have hv_enc := (hv_send_shape v (houts_mem' v hv)).1 hks
        unfold encSendEntry at hv_enc; rw [hlast] at hv_enc
        cases hw : runWrappedKg evKg <;> cases hp : pendingPreKey trN stateIdx <;> simp only [hw, hp] at hv_enc <;>
          first | (cases hv_enc; done) | (simp only [List.mem_singleton] at hv_enc; subst v; simp)
    | messageEncryptAbort _ _ => rw [messageEncryptAbort_ok_false] at hok; cases hok
    | messageDecrypt me stateIdx msgIdx pqIdx sI'
    | messageDecryptSkipped me stateIdx msgIdx _ pqIdx sI' =>
      obtain ⟨hpre0, hloc0, hok0, hr', hmsg_some, rawMsg, msg, hmsg_net, hp_msg, hp0_msg, hmac_msg⟩ :=
        by first | exact sim_messageDecrypt (by omega) hr hpre hok hd_next
                 | exact sim_messageDecryptSkipped hr hpre hok hd_next
      have hsv := stepView_projStep (runWrappedKg evKg) (by omega) hr hd_trN hr' hok hok0
        (fun _ _ _ _ _ hc => nomatch hc) (fun _ _ _ _ _ _ _ hc => nomatch hc)
        (fun _ _ _ _ _ heq => by first | (cases heq; done) | (injection heq with _ _ hmI _ _; subst hmI; exact hmsg_some))
        (fun _ _ _ _ _ _ heq => by first | (cases heq; done) | (injection heq with _ _ hmI _ _ _; subst hmI; exact hmsg_some))
      rw [← hvis] at hsv
      have hinp_eq : inp = ⟨.recv, [rawMsg],
          if runWrappedKg evKg then .preKeyInner (sessionBaseKeys trN stateIdx) else .whisper, none⟩ := by
        rw [hv_eq] at hvis
        simp only [stepView, hok, ↓reduceIte, decVis, hmsg_net, Option.map_some, Option.toList_some,
          List.cons_append, List.nil_append] at hvis; injection hvis
      have hdec_kinds := hrecv_kinds_of (hd := ⟨.recv, [rawMsg],
          if runWrappedKg evKg then .preKeyInner (sessionBaseKeys trN stateIdx) else .whisper, none⟩) rfl
        (fun v' hv' => by
          rw [hvis] at hv'
          simpa only [stepView, hok, ↓reduceIte, decVis, hmsg_net, Option.map_some, Option.toList_some,
            List.cons_append, List.nil_append] using hv')
      refine ⟨hpre0, hloc0, hok0, hr', hsv, by rw [hinp_eq],
        fun t ht _ => by rw [hinp_eq] at ht; simp at ht; subst t; exact termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr hmsg_net),
        by rw [hinp_eq]; cases runWrappedKg evKg <;> exact ⟨msg, hp_msg, hp0_msg, hmac_msg⟩,
        fun v hv hks => absurd hks (hdec_kinds v hv).1,
        fun v hv hks => absurd hks (hdec_kinds v (hvis.symm ▸ houts_mem' v hv)).1,
        fun v hv hka => (hdec_kinds v (hvis.symm ▸ houts_mem' v hv)).2 hka⟩
    | _ => cases hcls
  obtain ⟨hpre0, hloc0, hok0, hr', hsv_kg, hinp_shape, hinp_safe_pre, hmac_inp,
    hsend_wit, houts_send_lay, houts_acc_lay⟩ := hstep_sim
  have hsafe_vis := fun v (hv : v ∈ vis) => stepView_terms_safe (runWrappedKg evKg) hr hr' hok v (hvis ▸ hv)
  have hexit0 := (checkRunEventCompat_exit0_iff hcompat).mp hexit
  have hsv0 : stepView (projStep cfg s) tr0 (runWrapped ev0) = vis.map (projVisEntry cfg) := by
    rw [← hsv_kg]
    cases s with
    | aliceStart _ _ _ _ _ | bobStart _ _ _ _ _ _ _ => simp [projStep, stepView]
    | messageEncrypt _ _ _ _ =>
      have hwrap : runWrapped ev0 = runWrappedKg evKg := by
        cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits)
        obtain ⟨outKg, hexKg⟩ := hexit; obtain ⟨out0, hex0⟩ := hexit0
        unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat
        simp only [hexKg, hex0, Bool.and_eq_true, beq_iff_eq] at hcompat
        unfold runWrapped runWrappedKg; rw [hcmd, hcomp_hdr.2.1.symm.trans hcmd, hexKg, hex0]
        by_cases htag : outKg.head? = some wirePrekeyTag
        · simp only [htag, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcompat ⊢; rw [hcompat.2.2.1]
        · simp only [htag, beq_iff_eq, ↓reduceIte] at hcompat ⊢; rw [← hcompat.2.2]
      rw [hwrap]
    | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
      have hwrap : runWrapped ev0 = runWrappedKg evKg := by
        cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits)
        unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat
        simp only [Bool.and_eq_true, beq_iff_eq] at hcompat; exact hcompat.2.1.2.symm
      rw [hwrap]
    | messageEncryptAbort _ _ => rw [messageEncryptAbort_ok_false] at hok; cases hok
    | _ => cases hcls
  have hinp_mem : inp ∈ vis := by rw [hv_eq]; simp
  have hdrs_mem : ∀ d ∈ drs, d ∈ vis := fun d hd => by rw [hv_eq]; right; exact List.mem_append_left _ hd
  have houts_mem : ∀ o ∈ outs, o ∈ vis := fun o ho => by rw [hv_eq]; right; exact List.mem_append_right _ ho
  have hbme_of : ∀ {v : VisEntry} (hv : v ∈ vis), ∀ t ∈ v.terms, SafeTerm cfg t ∧ termDepth t ≤ cfg.M :=
    fun hv t ht => ⟨((hsafe_vis _ hv).1 t ht).1, (hvis_dep _ hv).1 t ht⟩
  have hrec_cmd : (inp.layout = .whisper ∨ (∃ eks, inp.layout = .preKeyInner eks) ∨ inp.layout = .preKeyRecv) →
      ∃ peer, evKg.cmd = .recv peer := fun hlo => by
    cases s with
    | bobStart _ _ _ _ _ _ _ | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
      cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits); exact ⟨_, rfl⟩
    | aliceStart _ _ _ _ _ | messageEncrypt _ _ _ _ => rw [hinp_shape] at hlo; rcases hlo with hc | ⟨_, hc⟩ | hc <;> cases hc
    | messageEncryptAbort _ _ => rw [messageEncryptAbort_ok_false] at hok; cases hok
    | _ => cases hcls
  have hbme_inp0 : BytesMatchEntry cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0
      (projGhost cfg) (inputKind ev0) ev0.input (projVisEntry cfg inp) := by
    rw [show inputKind ev0 = inputKindKg evKg by unfold inputKind inputKindKg; rw [← hcomp_hdr.2.1]; rfl]
    refine bytesMatchEntry_proj h hregA (hbme_of hinp_mem) ?_ hbme_inp
    cases s with
    | aliceStart _ _ _ _ _ =>
      rw [hinp_shape]; cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits)
      unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat; simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hlen⟩, hsp⟩, hss⟩, hkp⟩, hks⟩, hho⟩, hop⟩, _⟩ := hcompat.2; exact ⟨hlen, hsp, hss, hkp, hks, hho, hop⟩
    | bobStart _ _ _ _ _ _ _ =>
      rw [hinp_shape.1]; cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits)
      exact ⟨evKg, ev0, rfl, rfl, ⟨_, hcmd⟩, hexit, by unfold checkRunEventCompat at hcompat ⊢; rw [hcmd] at hcompat ⊢; exact hcompat⟩
    | messageEncrypt _ _ _ _ =>
      rw [hinp_shape]; cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits)
      unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat; simp only [Bool.and_eq_true, beq_iff_eq] at hcompat; exact hcompat.2.1
    | messageDecrypt _ sI _ _ _ | messageDecryptSkipped _ sI _ _ _ _ =>
      cases hcmd : evKg.cmd <;> (try rw [hcmd] at hfits; try cases hfits)
      cases hw : runWrappedKg evKg with
      | false =>
        have hl : inp.layout = .whisper := by rw [hinp_shape, hw]; rfl
        unfold BytesMatchEntryKeygen at hbme_inp; rw [hl] at hbme_inp ⊢; obtain ⟨_, _, hevKg_eq⟩ := hbme_inp.2
        by_contra hne; unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat
        simp only [hne, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcompat
        rw [hevKg_eq, parsePreKeyWire_whisper_none] at hcompat; cases hcompat.2.2
      | true =>
        have hl : inp.layout = .preKeyInner (sessionBaseKeys trN sI) := by rw [hinp_shape, hw]; rfl
        rw [hl]; refine ⟨fun ek hek => ⟨(hsafe_vis inp hinp_mem).2.1 _ hl ek hek, (hvis_dep inp hinp_mem).2 _ hl ek hek⟩, fun pKg hpKg => ?_⟩
        obtain ⟨p0, hp0, hbk, _, hmsg, hv, hik, _, _⟩ := checkRunEventCompat_recv_pKg hcmd hcompat hpKg
        exact ⟨p0, hp0, hv.symm, hik.symm, hbk.symm, hmsg.symm⟩
    | messageEncryptAbort _ _ => rw [messageEncryptAbort_ok_false] at hok; cases hok
    | _ => cases hcls
  have hdraws0 : DrawsMatch cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0 (projGhost cfg)
      (drs.map (projVisEntry cfg)) ev0.coins := by
    obtain ⟨pieces, hne, hpref, hfa⟩ := hdraws; refine ⟨pieces, hne, hcomp_hdr.2.2 ▸ hpref, ?_⟩
    have hfa_lift : ∀ {ps : List HwBytes} {ds : List VisEntry}, (∀ d ∈ ds, d ∈ vis) →
        List.Forall₂ (fun p v => BytesMatchEntryKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN cfg.gN .rng p v) ps ds →
        List.Forall₂ (fun p v => BytesMatchEntry cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0 (projGhost cfg) .rng p v) ps (ds.map (projVisEntry cfg)) := by
      intro ps ds hds hfa'; induction hfa' with
      | nil => exact .nil
      | @cons _ d _ _ hhd _ ih =>
        have hd_vis := hds d (by simp)
        refine .cons (bytesMatchEntry_proj h hregA (hbme_of hd_vis) ?_ hhd) (ih fun d' hd' => hds d' (by right; exact hd'))
        rcases ((hsafe_vis d hd_vis).2.2 hhd.1.symm).1 with h1 | ⟨_, h2⟩ <;> [rw [h1]; rw [h2]]
    exact hfa_lift hdrs_mem hfa
  have houts0 : OutputsMatch cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0 (projGhost cfg)
      ev0 (outs.map (projVisEntry cfg)) ids0 := by
    unfold OutputsMatch; unfold OutputsMatchKeygen at houts
    obtain ⟨outKg, hexKg⟩ := hexit; obtain ⟨out0, hex0⟩ := hexit0; rw [hexKg] at houts; rw [hex0, ← hcomp_hdr.2.1]
    cases hcmd : evKg.cmd with
    | keygen _ _ => unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat; simp at hcompat
    | init _ _ => rw [hcmd] at houts; simp at houts; rw [houts]; rfl
    | recv _ =>
      rw [hcmd] at houts; obtain ⟨v, hv_o, hbme_o⟩ := houts; have hv_vis := houts_mem v (by rw [hv_o]; simp)
      unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat; simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
      have hout_eq : outKg = out0 := by have := hcompat.2.1.1; rw [hexKg, hex0] at this; injection this with h'; injection h'
      exact ⟨projVisEntry cfg v, by rw [hv_o]; rfl,
        bytesMatchEntry_proj h hregA (hbme_of hv_vis) (by rw [houts_acc_lay v (by rw [hv_o]; simp) hbme_o.1.symm]; exact hout_eq) hbme_o⟩
    | send _ =>
      rw [hcmd] at houts; obtain ⟨v, hv_o, hbme_o⟩ := houts; have hv_vis := houts_mem v (by rw [hv_o]; simp)
      unfold checkRunEventCompat at hcompat; rw [hcmd] at hcompat; simp only [hexKg, hex0, Bool.and_eq_true, beq_iff_eq] at hcompat
      refine ⟨projVisEntry cfg v, by rw [hv_o]; rfl, bytesMatchEntry_proj h hregA (hbme_of hv_vis) ?_ hbme_o⟩
      rcases houts_send_lay v (by rw [hv_o]; simp) hbme_o.1.symm with hpk | hwh
      · unfold BytesMatchEntryKeygen at hbme_o; rw [hpk] at hbme_o ⊢
        have htag : outKg.head? = some wirePrekeyTag := by
          rcases hts : v.terms with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> rw [hts] at hbme_o <;> try (cases hbme_o.2; done)
          obtain ⟨_, _, _, _, hout_eq⟩ := hbme_o.2; rw [hout_eq]; rfl
        simp only [htag, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcompat
        rcases hidsKg : idsKg with _ | ⟨preKg, spkKg, kpkKg⟩; · rw [hidsKg] at hcompat; cases hcompat.2.2.2
        rcases hids0 : ids0 with _ | ⟨pre0, spk0, kpk0⟩; · rw [hidsKg, hids0] at hcompat; cases hcompat.2.2.2
        rw [hidsKg, hids0] at hcompat; simp only [Bool.and_eq_true] at hcompat
        exact ⟨preKg, spkKg, kpkKg, pre0, spk0, kpk0, rfl, rfl, hcompat.2.2.2.1⟩
      · unfold BytesMatchEntryKeygen at hbme_o; rw [hwh] at hbme_o ⊢; obtain ⟨_, _, hout_eq⟩ := hbme_o.2
        have htag : outKg.head? ≠ some wirePrekeyTag := by rw [hout_eq]; intro hc; injection hc with hc; exact absurd hc (by decide)
        simp only [htag, ↓reduceIte] at hcompat; exact beq_iff_eq.mp hcompat.2.2
  have hrf0 := readsFaithfully_proj h hr (fun _ _ => hexit) hcompat hrec_cmd
    (fun t ht hne => ⟨hinp_safe_pre t ht hne, (hvis_dep inp hinp_mem).1 t ht⟩) hbme_inp hmac_inp hrf
  have hpf0 := pathFaithfulAt_proj h hr hd_trN hfits hexit hcompat (by cases s <;> first | exact hinp_shape.2 | trivial) hpf
  have hfits0 : (projStep cfg s).FitsCmd ev0.cmd := by
    rw [← hcomp_hdr.2.1]; cases hcmd : evKg.cmd <;> rw [hcmd] at hfits <;> cases s <;> exact hfits
  have hpeer0 : (projStep cfg s).MatchesSetupPeer (compRecordsReal cfg.interp' cfg.w) := by
    cases s with
    | aliceStart _ _ _ _ _ => exact hpeer.trans hB
    | bobStart _ _ _ _ _ _ _ => exact hpeer.trans hA
    | _ => dsimp only [projStep]; trivial
  exact ⟨hpre0, hloc0, hok0, hr',
    ⟨by rw [projStep_cls]; exact hcls, by rw [projStep_party?, ← hcomp_hdr.1]; exact hpty,
     hfits0, hpeer0, hok0, hexit0, hsv0.symm, projVisEntry cfg inp, drs.map (projVisEntry cfg), outs.map (projVisEntry cfg),
     by rw [hv_eq, List.map_cons, List.map_append], hbme_inp0, hdraws0, houts0, hrf0, hpf0⟩,
    fun v hv hkr => ((hsafe_vis v hv).2.2 hkr).2, hsend_wit⟩

/-- Projects a single clean `EnvMatchesKeygen` step (`.leak p k` via `.exposeKey`/`.exposeSpqr`/
`.exposeSkipped`) onto legacy `EnvMatches`. -/
theorem envMatches_proj {cfg : ProjCfg} {trN tr0 : ExecTrace} {s : Step}
    {eKg e0 : EnvEvent} {vis : List VisEntry}
    (h : ProjHyps cfg) (hM4 : 4 ≤ cfg.M) (hregA : keygenRegId cfg.ks.coinsA = cfg.w.regIdA)
    (hr : TraceRel cfg trN tr0) (hloc : s.LocalOk trN) (hd_next : TraceDepthLe cfg.M (s.next trN))
    (hvis_dep : ∀ v ∈ vis, ∀ t ∈ v.terms, termDepth t ≤ cfg.M)
    (hEnv : EnvMatchesKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN cfg.gN trN s eKg vis)
    (heq : eKg = e0) (hclean : checkEnvEventClean cfg.ks cfg.w eKg = true) :
    (projStep cfg s).PreCond tr0 ∧ (projStep cfg s).LocalOk tr0 ∧ (projStep cfg s).ok tr0 = true ∧
    TraceRel cfg (s.next trN) ((projStep cfg s).next tr0) ∧
    EnvMatches cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0 (projGhost cfg)
      tr0 (projStep cfg s) e0 (vis.map (projVisEntry cfg)) ∧
    (∀ v ∈ vis, v.kind ≠ .rng ∧ v.kind ≠ .send) := by
  subst heq; have hd_trN : TraceDepthLe cfg.M trN := traceDepthLe_of_le (step_le_next s trN) hd_next
  cases eKg with
  | leak p k =>
    have hexp := env_leak_is_expose h hr hclean hEnv
    obtain ⟨hcls, _, hpty, hvis, v, hv_eq, hbme⟩ := hEnv
    have hokN := expose_ok_of_stepView_cons hexp (hv_eq ▸ hvis.symm)
    have hlay := expose_layout_leakRecord hexp (hv_eq ▸ hvis.symm)
    obtain ⟨hpre0, hloc0, hok0, hr'⟩ : (projStep cfg s).PreCond tr0 ∧ (projStep cfg s).LocalOk tr0 ∧
        (projStep cfg s).ok tr0 = true ∧ TraceRel cfg (s.next trN) ((projStep cfg s).next tr0) := by
      rcases hexp with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      · exact sim_exposeKey (by omega) hr hloc hokN hd_next
      · exact sim_exposeSpqr hr hloc hokN hd_next
      · exact sim_exposeSkipped (by omega) hr hloc hokN hd_next
    have hsv := stepView_projStep false (by omega) hr hd_trN hr' hokN hok0
      (fun _ _ _ _ _ hc => by rcases hexp with ⟨_,_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl⟩ <;> cases hc)
      (fun _ _ _ _ _ _ _ hc => by rcases hexp with ⟨_,_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl⟩ <;> cases hc)
      (fun _ _ _ _ _ hc => by rcases hexp with ⟨_,_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl⟩ <;> cases hc)
      (fun _ _ _ _ _ _ hc => by rcases hexp with ⟨_,_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl⟩ <;> cases hc)
    rw [← hvis] at hsv
    have hsafe_v := stepView_terms_safe false hr hr' hokN v (by rw [← hvis, hv_eq]; simp)
    have hbme0 := bytesMatchEntry_proj (ids0 := none) h hregA
      (fun t ht => ⟨(hsafe_v.1 t ht).1, hvis_dep v (by rw [hv_eq]; simp) t ht⟩) (by rw [hlay]) hbme
    refine ⟨hpre0, hloc0, hok0, hr',
      ⟨by rw [projStep_cls]; exact hcls, by rcases hexp with ⟨_,_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl⟩ <;> trivial,
       fun q hq => hpty q (by rwa [projStep_party?] at hq), hsv.symm, projVisEntry cfg v, by rw [hv_eq]; rfl, hbme0⟩,
      fun v' hv' => by rw [hv_eq, List.mem_singleton] at hv'; subst hv'; rw [← hbme.1]; exact ⟨by decide, by decide⟩⟩
  | _ => simp [checkEnvEventClean] at hclean

/-! ## 4. Lockstep Induction on `MatchesEventsAtKeygen`, `GhostWF`, `ModelRunWF` -/

private theorem sim_invisible_steps {cfg : ProjCfg} {trN tr0 : ExecTrace} {pre : List Step}
    (hr : TraceRel cfg trN tr0) (hwf : StepsWF pre trN)
    (hinv : ∀ x ∈ pre, x.cls = .invisible) (hd_end : TraceDepthLe cfg.M (runSteps pre trN)) :
    StepsWF (pre.map (projStep cfg)) tr0 ∧ TraceRel cfg (runSteps pre trN) (runSteps (pre.map (projStep cfg)) tr0) := by
  induction pre generalizing trN tr0 with
  | nil => exact ⟨trivial, hr⟩
  | cons s ss ih =>
    obtain ⟨hpre, _, hwf_rest⟩ := hwf; have hcls := hinv s (by simp)
    cases s with
    | network msg =>
      obtain ⟨hpre0, hloc0, _, hr1⟩ := sim_network hr hpre (traceDepthLe_of_le (runSteps_le ss _) hd_end)
      obtain ⟨hwf0, hr_end⟩ := ih hr1 hwf_rest (fun x hx => hinv x (by right; exact hx)) hd_end
      exact ⟨⟨hpre0, hloc0, hwf0⟩, hr_end⟩
    | _ => cases hcls

private theorem matchesEventsAt_prepend_invisible {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ids : Option BundlePreKeyIds} {tr : ExecTrace} {pre ss : List Step}
    {evs : List CliEvent} {vis : List VisEntry}
    (hpre : ∀ x ∈ pre, x.cls = .invisible)
    (hm : MatchesEventsAt interp r S g ids (runSteps pre tr) ss evs vis) :
    MatchesEventsAt interp r S g ids tr (pre ++ ss) evs vis := by
  have hcomb : ∀ {pre' : List Step}, (∀ x ∈ pre', x.cls = .invisible) → ∀ x ∈ pre ++ pre', x.cls = .invisible :=
    fun hpre' x hx => (List.mem_append.mp hx).elim (hpre x) (hpre' x)
  cases hm with
  | nil hss => exact .nil (hcomb hss)
  | run1 hpre' hrun hrest => rw [← List.append_assoc]; exact .run1 (hcomb hpre') (by rw [runSteps_append]; exact hrun) (by rw [runSteps_append]; exact hrest)
  | run0 hpre' hrej hrest => rw [← List.append_assoc]; exact .run0 (hcomb hpre') hrej (by rw [runSteps_append]; exact hrest)
  | env hpre' henv hrest => rw [← List.append_assoc]; exact .env (hcomb hpre') (by rw [runSteps_append]; exact henv) (by rw [runSteps_append]; exact hrest)

private theorem matchesEventsAtKeygen_party_ok {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {idsKg : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {trN : ExecTrace} {ssN : List Step} {evsKg : List CliEventKg} {visN : List VisEntry}
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g idsKg bobBk trN ssN evsKg visN) :
    ∀ (i : Nat) (si : Step), ssN[i]? = some si → si.cls = .party → si.ok (runSteps (ssN.take i) trN) = true := by
  have hcons : ∀ {tr' : ExecTrace} {pre ss' : List Step} {s : Step},
      (∀ x ∈ pre, x.cls = .invisible) → (s.cls = .party → s.ok (runSteps pre tr') = true) →
      (∀ (i : Nat) (si : Step), ss'[i]? = some si → si.cls = .party → si.ok (runSteps (ss'.take i) (s.next (runSteps pre tr'))) = true) →
      ∀ (i : Nat) (si : Step), (pre ++ s :: ss')[i]? = some si → si.cls = .party → si.ok (runSteps ((pre ++ s :: ss').take i) tr') = true := by
    intro tr' pre ss' s hpre hs_ok ih i si hi hcls
    by_cases hlt : i < pre.length
    · rw [List.getElem?_append_left hlt] at hi; rw [hpre si (List.mem_of_getElem? hi)] at hcls; cases hcls
    · have hge := Nat.not_lt.mp hlt; rw [List.getElem?_append_right hge] at hi
      by_cases heq : i = pre.length
      · subst heq; simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; rw [List.take_left]; exact hs_ok hcls
      · have hsub : i - pre.length = (i - pre.length - 1) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ] at hi
        have htake : (pre ++ s :: ss').take i = pre ++ s :: ss'.take (i - pre.length - 1) := by
          rw [List.take_append, List.take_of_length_le hge]; congr 1; conv_lhs => rw [hsub, List.take_succ_cons]
        rw [htake, runSteps_append, runSteps]; exact ih (i - pre.length - 1) si hi hcls
  induction hm with
  | nil hss => intro i si hi hcls; rw [hss si (List.mem_of_getElem? hi)] at hcls; cases hcls
  | run1 hpre hrun _ ih => exact hcons hpre (fun _ => hrun.2.2.2.2.1) ih
  | @run0 _ _ _ pre _ _ _ _ hpre _ _ ih =>
    intro i si hi hcls
    by_cases hlt : i < pre.length
    · rw [List.getElem?_append_left hlt] at hi; rw [hpre si (List.mem_of_getElem? hi)] at hcls; cases hcls
    · have hge := Nat.not_lt.mp hlt; rw [List.getElem?_append_right hge] at hi
      rw [List.take_append, List.take_of_length_le hge, runSteps_append]; exact ih _ si hi hcls
  | @env _ _ _ _ _ _ ev _ _ _ hpre henv _ ih =>
    exact hcons hpre (fun hcls => by
      cases ev with
      | leak _ _ | breakDH | breakKEM => rw [henv.1] at hcls; cases hcls
      | invertDH _ _ | invertKEM _ _ => obtain ⟨_, rfl, _⟩ := henv; cases hcls
      | registerCorrupt _ _ => cases henv) ih
  | clear _ ih => exact ih

/-- Core lockstep induction projecting `MatchesEventsAtKeygen` + `StepsWF` + `TraceRel` onto
legacy `MatchesEventsAt` + `StepsWF` + `TraceRel`, along with the `.rng` and `.send` metadata
needed for `GhostWF`. -/
theorem matchesEventsAtKeygen_proj {cfg : ProjCfg}
    (h : ProjHyps cfg) (hM4 : 4 ≤ cfg.M)
    (hA : cfg.ks.alice = "alice") (hB : cfg.ks.bob = "bob")
    (hregA : keygenRegId cfg.ks.coinsA = cfg.w.regIdA)
    {idsKg : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {trN : ExecTrace} {ssN : List Step} {evsKg : List CliEventKg} {visN : List VisEntry}
    (hm : MatchesEventsAtKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN
      cfg.gN idsKg bobBk trN ssN evsKg visN) :
    ∀ {tr0 : ExecTrace} {ids0 : Option BundlePreKeyIds} {evs0 : List CliEvent},
      TraceRel cfg trN tr0 → StepsWF ssN trN → TraceDepthLe cfg.M (runSteps ssN trN) →
      VisDepthOk cfg.M visN → checkEventsCompatAt cfg.ks cfg.w idsKg ids0 evsKg evs0 = true →
      MatchesEventsAt cfg.interp' (compRecordsReal cfg.interp' cfg.w) cfg.S0 (projGhost cfg)
        ids0 tr0 (ssN.map (projStep cfg)) evs0 (visN.map (projVisEntry cfg)) ∧
      StepsWF (ssN.map (projStep cfg)) tr0 ∧
      TraceRel cfg (runSteps ssN trN) (runSteps (ssN.map (projStep cfg)) tr0) ∧
      RngMeta cfg visN ∧ SendMeta cfg visN := by
  have hinv_map : ∀ {pre : List Step}, (∀ x ∈ pre, x.cls = .invisible) →
      ∀ x ∈ pre.map (projStep cfg), x.cls = .invisible := fun hpre x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; rw [projStep_cls]; exact hpre y hy
  induction hm with
  | nil hss =>
    intro tr0 ids0 evs0 hr hwf hd_end _ hcompat
    cases evs0 with
    | cons _ _ => simp [checkEventsCompatAt] at hcompat
    | nil =>
      obtain ⟨hwf0, hr_end⟩ := sim_invisible_steps hr hwf hss hd_end
      exact ⟨.nil (hinv_map hss), hwf0, hr_end, (fun _ hv => nomatch hv), (fun _ hv => nomatch hv)⟩
  | run1 hpre hrun hrest ih =>
    rename_i idsKg' bobBk' trN' pre s ss' evKg evsKg' v vs
    intro tr0 ids0 evs0 hr hwf hd_end hvis_dep hcompat
    rcases evs0 with _ | ⟨ev0 | _, rest0⟩ <;> try (simp [checkEventsCompatAt] at hcompat; done)
    simp only [checkEventsCompatAt, Bool.and_eq_true] at hcompat; obtain ⟨hrun_c, hrest_c⟩ := hcompat
    obtain ⟨hwf_pre, hpre_s, hloc_s, hwf_ss⟩ := stepsWF_append.mp hwf
    have hd_next : TraceDepthLe cfg.M (s.next (runSteps pre trN')) :=
      traceDepthLe_of_le (by rw [runSteps_append, runSteps]; exact runSteps_le ss' _) hd_end
    obtain ⟨hwf_pre0, hr_pre⟩ := sim_invisible_steps hr hwf_pre hpre (traceDepthLe_of_le (step_le_next s _) hd_next)
    obtain ⟨hpre0, hloc0, _, hr_s, hrun0, hrng_v, hsend_v⟩ :=
      runMatches_proj h hM4 hA hB hregA hr_pre hpre_s hloc_s hd_next
        (fun u hu => hvis_dep u (List.mem_append_left _ hu)) hrun hrun_c
    have hidsKg_eq : (match evKg.exit, evKg.cmd with | some (0, _), .init _ _ => some (bundlePreKeyIdsKg evKg.input) | _, _ => idsKg') =
        nextBundleIdsKg idsKg' evKg := by
      obtain ⟨_, hexKg⟩ := hrun.2.2.2.2.2.1; rw [hexKg]; unfold nextBundleIdsKg; cases evKg.cmd <;> rfl
    have hids0_eq : (match ev0.exit, ev0.cmd with | some (0, _), .init _ _ => some (bundlePreKeyIds ev0.input) | _, _ => ids0) =
        nextBundleIds ids0 ev0 := by
      obtain ⟨_, hex0⟩ := hrun0.2.2.2.2.2.1; rw [hex0]; unfold nextBundleIds; cases ev0.cmd <;> rfl
    obtain ⟨hm_rest, hwf_rest0, hr_end, hrng_vs, hsend_vs⟩ :=
      ih (ids0 := nextBundleIds ids0 ev0) (evs0 := rest0) hr_s hwf_ss
        (by rwa [runSteps_append, runSteps] at hd_end)
        (fun u hu => hvis_dep u (List.mem_append_right _ hu)) (by rw [← hidsKg_eq, ← hids0_eq]; exact hrest_c)
    exact ⟨by rw [List.map_append, List.map_cons, List.map_append]; exact .run1 (hinv_map hpre) hrun0 hm_rest,
      by rw [List.map_append, List.map_cons]; exact stepsWF_append.mpr ⟨hwf_pre0, hpre0, hloc0, hwf_rest0⟩,
      by rw [runSteps_append, runSteps, List.map_append, List.map_cons, runSteps_append, runSteps]; exact hr_end,
      fun u hu hkr => (List.mem_append.mp hu).elim (fun h1 => hrng_v u h1 hkr) (fun h2 => hrng_vs u h2 hkr),
      fun u hu hks => (List.mem_append.mp hu).elim (fun h1 => hsend_v u h1 hks) (fun h2 => hsend_vs u h2 hks)⟩
  | run0 hpre hrej hrest ih =>
    rename_i idsKg' bobBk' trN' pre ss' evKg evsKg' vs
    intro tr0 ids0 evs0 hr hwf hd_end hvis_dep hcompat
    rcases evs0 with _ | ⟨ev0 | _, rest0⟩ <;> try (simp [checkEventsCompatAt] at hcompat; done)
    simp only [checkEventsCompatAt, Bool.and_eq_true] at hcompat; obtain ⟨hrun_c, hrest_c⟩ := hcompat
    obtain ⟨hwf_pre, hwf_ss⟩ := stepsWF_append.mp hwf
    obtain ⟨hwf_pre0, hr_pre⟩ := sim_invisible_steps hr hwf_pre hpre
      (traceDepthLe_of_le (by rw [runSteps_append]; exact runSteps_le ss' _) hd_end)
    have hrej0 : RunRejected ev0 := fun out0 hex0 =>
      let ⟨o, ho⟩ := (checkRunEventCompat_exit0_iff hrun_c).mpr ⟨out0, hex0⟩; hrej o ho
    have hids_eq : ∀ {α : Type} (ev : RunEvent) (hre : ∀ o, ev.exit ≠ some (0, o)) (f : HwBytes → α) (x : Option α),
        (match ev.exit, ev.cmd with | some (0, _), .init _ _ => some (f ev.input) | _, _ => x) = x :=
      fun ev hre _ _ => by rcases hex : ev.exit with _ | ⟨_ | _, o⟩ <;> first | rfl | exact absurd hex (hre o)
    obtain ⟨hm_rest, hwf_rest0, hr_end, hrng_vs, hsend_vs⟩ :=
      ih (ids0 := ids0) (evs0 := rest0) hr_pre hwf_ss (by rwa [runSteps_append] at hd_end) hvis_dep
        (by rw [← hids_eq evKg hrej bundlePreKeyIdsKg idsKg', ← hids_eq ev0 hrej0 bundlePreKeyIds ids0]; exact hrest_c)
    exact ⟨by rw [List.map_append]; exact .run0 (hinv_map hpre) hrej0 hm_rest,
      by rw [List.map_append]; exact stepsWF_append.mpr ⟨hwf_pre0, hwf_rest0⟩,
      by rw [runSteps_append, List.map_append, runSteps_append]; exact hr_end, hrng_vs, hsend_vs⟩
  | env hpre henv hrest ih =>
    rename_i idsKg' bobBk' trN' pre s ss' eKg evsKg' v vs
    intro tr0 ids0 evs0 hr hwf hd_end hvis_dep hcompat
    rcases evs0 with _ | ⟨_ | e0, rest0⟩ <;> try (simp [checkEventsCompatAt] at hcompat; done)
    simp only [checkEventsCompatAt, Bool.and_eq_true, envEventEq_eq_true_iff] at hcompat
    obtain ⟨⟨heq_e, hclean⟩, hrest_c⟩ := hcompat
    obtain ⟨hwf_pre, _, hloc_s, hwf_ss⟩ := stepsWF_append.mp hwf
    have hd_next : TraceDepthLe cfg.M (s.next (runSteps pre trN')) :=
      traceDepthLe_of_le (by rw [runSteps_append, runSteps]; exact runSteps_le ss' _) hd_end
    obtain ⟨hwf_pre0, hr_pre⟩ := sim_invisible_steps hr hwf_pre hpre (traceDepthLe_of_le (step_le_next s _) hd_next)
    obtain ⟨hpre0, hloc0, _, hr_s, henv0, hnot_rs⟩ :=
      envMatches_proj h hM4 hregA hr_pre hloc_s hd_next
        (fun u hu => (hvis_dep u (List.mem_append_left _ hu)).1) henv heq_e hclean
    obtain ⟨hm_rest, hwf_rest0, hr_end, hrng_vs, hsend_vs⟩ :=
      ih hr_s hwf_ss (by rwa [runSteps_append, runSteps] at hd_end)
        (fun u hu => hvis_dep u (List.mem_append_right _ hu)) hrest_c
    exact ⟨by rw [List.map_append, List.map_cons, List.map_append]; exact .env (hinv_map hpre) henv0 hm_rest,
      by rw [List.map_append, List.map_cons]; exact stepsWF_append.mpr ⟨hwf_pre0, hpre0, hloc0, hwf_rest0⟩,
      by rw [runSteps_append, runSteps, List.map_append, List.map_cons, runSteps_append, runSteps]; exact hr_end,
      fun u hu hkr => (List.mem_append.mp hu).elim (fun h1 => absurd hkr (hnot_rs u h1).1) (fun h2 => hrng_vs u h2 hkr),
      fun u hu hks => (List.mem_append.mp hu).elim (fun h1 => absurd hks (hnot_rs u h1).2) (fun h2 => hsend_vs u h2 hks)⟩
  | clear _ ih => intro _ _ _ hr hwf hd_end hvis_dep hcompat; exact ih hr hwf hd_end hvis_dep hcompat

private theorem ghostWF_proj {cfg : ProjCfg} (h : ProjHyps cfg)
    (hAAddr : cfg.ks.aliceAddr = ⟨aliceUuid, 1⟩) (hBAddr : cfg.ks.bobAddr = ⟨bobUuid, 1⟩)
    {visN : List VisEntry} (hgwfN : GhostWFKeygen cfg.ks cfg.gN visN)
    (hrng : RngMeta cfg visN) (hsend : SendMeta cfg visN) :
    GhostWF (projGhost cfg) (visN.map (projVisEntry cfg)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v0 hv0 hkr ts n hn hmem
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv0; dsimp only [projVisEntry] at hkr hmem
    obtain ⟨t, ht_mem, ht_eq⟩ := List.mem_map.mp hmem; obtain ⟨ts', n', rfl, hge⟩ := hrng v hv hkr t ht_mem
    rw [projTerm_randTerm] at ht_eq
    have hts_eq : ts' = ts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp ht_eq)
    have hn_eq : n' = n := congrArg DY.Random.Random.size (DY.BytesView.pack_inj.mp ht_eq)
    subst hts_eq; subst hn_eq
    have hnot11 : (ts', n') ≠ (11, 64) ∧ (ts', n') ≠ (16, 64) ∧ (ts', n') ≠ (17, 64) := by
      unfold baseTotal baseLen SetupBridge.extraDelta at hge
      cases hw : cfg.w.withOpk <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] at hge <;>
        exact ⟨(fun hc => by injection hc; omega), (fun hc => by injection hc; omega), (fun hc => by injection hc; omega)⟩
    simp only [projGhost, hnot11.1, hnot11.2.1, hnot11.2.2, ↓reduceIte]
    exact hgwfN.1 v hv hkr ts' n' hn ht_mem
  · intro t; dsimp only [projGhost]; split
    · rw [← hAAddr, ← hBAddr]; exact hgwfN.2.1 _
    · exact Or.inl rfl
  · intro v0 hv0 hks
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv0; dsimp only [projVisEntry] at hks ⊢; constructor
    · intro hlay ek0 ct0 msg0 pm0 hts hpm0
      have hv_lay : v.layout = .preKeySend := by cases hl : v.layout <;> simp [hl, projVisLayout] at hlay ⊢
      rcases hvt : v.terms with _ | ⟨ek, _ | ⟨ct, _ | ⟨msg, _ | _⟩⟩⟩ <;> rw [hvt] at hts <;> try (cases hts; done)
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at hts; obtain ⟨_, _, hmsg_eq, _⟩ := hts; subst msg0
      obtain ⟨pm, hpm, hpm_proj, hsw, hdw⟩ := (hsend v hv hks).1 hv_lay ek ct msg hvt
      have := Option.some.inj (hpm0.symm.trans hpm_proj); subst this
      dsimp only [projTRSignalMsg]; rw [projGhost_addr_projTerm cfg h.hM hsw hdw]
      have := (hgwfN.2.2 v hv hks).1 hv_lay ek ct msg pm hvt hpm; rwa [hAAddr, hBAddr] at this
    · intro hlay msg0 pm0 hts hpm0
      have hv_lay : v.layout = .whisper := by cases hl : v.layout <;> simp [hl, projVisLayout] at hlay ⊢
      rcases hvt : v.terms with _ | ⟨msg, _ | _⟩ <;> rw [hvt] at hts <;> try (cases hts; done)
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at hts; obtain ⟨hmsg_eq, _⟩ := hts; subst msg0
      obtain ⟨pm, hpm, hpm_proj, hsw, hdw⟩ := (hsend v hv hks).2 hv_lay msg hvt
      have := Option.some.inj (hpm0.symm.trans hpm_proj); subst this
      dsimp only [projTRSignalMsg]; rw [projGhost_addr_projTerm cfg h.hM hsw hdw]
      exact (hgwfN.2.2 v hv hks).2 hv_lay msg pm hvt hpm

private theorem stepsStateFaithful_proj {cfg : ProjCfg} {ssN : List Step}
    (hparty_ok : ∀ (i : Nat) (si : Step), ssN[i]? = some si → si.cls = .party → si.ok (runTraceN cfg.ks (ssN.take i)) = true)
    (hsfN : DY.Libsignal.Composed.Refinement.Keygen.StepsStateFaithfulN cfg.ks ssN) :
    StepsStateFaithful (compRecordsReal cfg.interp' cfg.w) (padNetSteps cfg ++ ssN.map (projStep cfg)) := by
  intro i j si0 sj0 p k b hij hi hj hload_i _ hload_j
  set P := padNetSteps cfg
  have hi_ge : P.length ≤ i := by
    by_contra hlt; rw [List.getElem?_append_left (Nat.lt_of_not_le hlt)] at hi
    rw [padNetSteps_stateLoad?_none cfg si0 (List.mem_of_getElem? hi)] at hload_i; cases hload_i
  have hj_ge := Nat.le_trans hi_ge (Nat.le_of_lt hij)
  rw [List.getElem?_append_right hi_ge, List.getElem?_map] at hi
  rw [List.getElem?_append_right hj_ge, List.getElem?_map] at hj
  cases hsiN : ssN[i - P.length]? with
  | none => rw [hsiN] at hi; cases hi
  | some siN =>
    rw [hsiN] at hi; injection hi with hsi_eq; subst hsi_eq
    cases hsjN : ssN[j - P.length]? with
    | none => rw [hsjN] at hj; cases hj
    | some sjN =>
      rw [hsjN] at hj; injection hj with hsj_eq; subst hsj_eq; rw [projStep_stateLoad?] at hload_i hload_j
      have hcls_i : siN.cls = DY.Libsignal.Composed.Refinement.StepClass.party := by
        cases siN <;> simp [Step.stateLoad?] at hload_i <;> rfl
      exact hsfN (i - P.length) (j - P.length) siN sjN p k b (by omega) hsiN hsjN hload_i (hparty_ok _ _ hsiN hcls_i) hload_j

/-! ## 5. Top-Level Block 1 Theorems: `explainsKeygen_to_legacy` & `not_explainsKeygen_of_legacy` -/

/-- Fixed-depth projection bundle returned by `explainsKeygen_to_legacy`, giving both the legacy
`Explains` witness and the internal `ProjCfg` / `TraceRel` / depth bounds reused by Block 2–3. -/
structure ProjectedExplainsAt (M : Nat) (interp : ExternInterpretation) (ks : KeygenSetup)
    (w : PQXDHSpqrSetup) (gN : Ghost) (ssN : List Step) (visN : List VisEntry)
    (evs0 : List CliEvent) : Prop where
  hM4 : 4 ≤ M
  hHyps : ProjHyps ⟨interp, ks, w, gN, M⟩
  hExp0 : Explains (ProjCfg.interp' ⟨interp, ks, w, gN, M⟩)
    (compRecordsReal (ProjCfg.interp' ⟨interp, ks, w, gN, M⟩) w)
    (ProjCfg.S0 ⟨interp, ks, w, gN, M⟩) (projGhost ⟨interp, ks, w, gN, M⟩)
    (padNetSteps ⟨interp, ks, w, gN, M⟩ ++ ssN.map (projStep ⟨interp, ks, w, gN, M⟩))
    (visN.map (projVisEntry ⟨interp, ks, w, gN, M⟩)) evs0
  hRel : TraceRel ⟨interp, ks, w, gN, M⟩ (runTraceN ks ssN)
    (runTrace (compRecordsReal (ProjCfg.interp' ⟨interp, ks, w, gN, M⟩) w)
      (padNetSteps ⟨interp, ks, w, gN, M⟩ ++ ssN.map (projStep ⟨interp, ks, w, gN, M⟩)))
  hDepth : TraceDepthLe M (runTraceN ks ssN)
  hVisDepth : maxDepthOfVis visN ≤ M

/-- Full projection bundle returned by `explainsKeygen_to_legacy`. -/
@[expose] def ProjectedExplains (interp : ExternInterpretation) (ks : KeygenSetup)
    (w : PQXDHSpqrSetup) (gN : Ghost) (ssN : List Step) (visN : List VisEntry)
    (evs0 : List CliEvent) : Prop :=
  ∃ M, ProjectedExplainsAt M interp ks w gN ssN visN evs0

/-- **Block 1 Main Theorem (`ExplainsKeygen → Explains`, 100% Black-Box for All 31 Bugs):**
Projects any directory-opaque `ExplainsKeygen` explanation `(gN, ssN, visN)` of `evsKg` onto a
legacy `Explains` explanation of compatible `evs0` under `patchInterpForKeygen`, `compRecordsReal`,
and `bridgeSem` (`RealSpqrMatch`). -/
theorem explainsKeygen_to_legacy {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {gN : Ghost} {ssN : List Step} {visN : List VisEntry}
    {evsKg : List CliEventKg} {evs0 : List CliEvent}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hevs : checkEventsCompat ks w evsKg evs0 = true)
    (hexp : ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
      gN ssN visN evsKg) :
    ProjectedExplains interp ks w gN ssN visN evs0 := by
  let M : Nat := max 4 (max (maxDepthOfTrace (runTraceN ks ssN)) (maxDepthOfVis visN))
  let cfg : ProjCfg := ⟨interp, ks, w, gN, M⟩
  have hM4 : 4 ≤ M := Nat.le_max_left _ _
  have hTd : maxDepthOfTrace (runTraceN ks ssN) ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hVd : maxDepthOfVis visN ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hHyps : ProjHyps cfg :=
    projHyps_of_compat hc (Nat.le_trans (by decide : 1 ≤ 4) hM4) hcompat
      (extractBobPub_of_partyPublicMatches hc hcompat hexp.1.2) hexp.2.1.1
  let r0 := compRecordsReal cfg.interp' w
  have hr0_ne : r0.alice ≠ r0.bob := by dsimp only [r0, compRecordsReal]; decide
  have hr_setup := traceRel_setup cfg r0 hcompat.1 hcompat.2.1 hr0_ne rfl
    hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1 hM4
  have hd_end := traceDepthLe_mono_M hTd (traceDepthLe_maxDepthOfTrace (runTraceN ks ssN))
  have hvis_dep : VisDepthOk M visN := fun v hv =>
    ⟨fun t ht => Nat.le_trans (visEntry_term_depth hv ht) hVd,
     fun eks hl ek hek => Nat.le_trans (visEntry_preKeyInner_depth hv hl hek) hVd⟩
  obtain ⟨hm0, hwf_ss0, hr_end, hrng, hsend⟩ :=
    matchesEventsAtKeygen_proj hHyps hM4 hcompat.1 hcompat.2.1 hcompat.2.2.2.2.2.2.2.2.2.1
      hexp.2.2.2.2 hr_setup hexp.2.2.2.1.2.2.1 hd_end hvis_dep hevs
  exact ⟨M, hM4, hHyps,
    ⟨ghostAndSemMatchSetup_projGhost cfg hHyps hreal,
     ghostWF_proj hHyps hcompat.2.2.1 hcompat.2.2.2.1 hexp.2.2.1 hrng hsend,
     ⟨setupRandoms_length r0 hr0_ne, setupTrace_reachable r0,
      stepsWF_append.mpr ⟨stepsWF_padNetSteps cfg (setupTrace r0), hwf_ss0⟩,
      stepsStateFaithful_proj (matchesEventsAtKeygen_party_ok hexp.2.2.2.2) hexp.2.2.2.1.2.2.2⟩,
     matchesEventsAt_prepend_invisible (padNetSteps_invisible cfg) hm0⟩,
    by unfold runTrace; rw [runSteps_append]; exact hr_end, hd_end, hVd⟩

/-- **Block 1 Black-Box Refutation (`¬ Explains → ¬ ExplainsKeygen`, All 31 Bugs):**
Lifts any legacy `NoFullExplains` proof (quantified over `CliSetupMatchesRealPinned` and
`RealSpqrMatch`) directly to `¬ ExplainsKeygen` for `evsKg`. -/
theorem not_explainsKeygen_of_legacy {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {evsKg : List CliEventKg} {evs0 : List CliEvent}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hevs : checkEventsCompat ks w evsKg evs0 = true)
    (hno : ∀ (interp' : ExternInterpretation) (r0 : ProtocolSetup)
      (S : OpaqueSymbolSemantics) (g : Ghost) (ss : List Step) (vis : List VisEntry),
      CliSetupMatchesRealPinned w (interp', realCliHooks) r0 → RealSpqrMatch S →
      ¬ Explains interp' r0 S g ss vis evs0) :
    ∀ (gN : Ghost) (ssN : List Step) (visN : List VisEntry),
      ¬ ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
        gN ssN visN evsKg := fun _ _ _ hexp =>
  let ⟨_, hp⟩ := explainsKeygen_to_legacy hc hreal hcompat hevs hexp
  hno _ _ _ _ _ _ (cliSetupMatchesRealPinned_of_keygen hc hreal hcompat)
    (realSpqrMatch_bridgeSem interp ks) hp.hExp0

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
