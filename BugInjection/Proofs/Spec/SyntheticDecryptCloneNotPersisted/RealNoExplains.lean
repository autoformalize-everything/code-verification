/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.TraceState7003
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean2BobStart7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.StepPin7003Kit
import DY.Bytes.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.EquationalTheory.DiffieHellman
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach
import Symbolic.Proofs.Swarm.UA.XlateSteps
import BugInjection.Proofs.Spec.Common443.Census443Defs
import BugInjection.Proofs.Spec.Common443.CliCoinSplit
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CliEventBridge
import BugInjection.Proofs.Spec.Common443.CompMemoInjGt
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman

/-!
# Real-Primitive Prefix Pinning, Step-1 Non-Collision, and Whole-Trace `Explains` Refutation (`RealNoExplains.lean`)
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false

namespace Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted

open CryptoProofLib.Refinement (ExternInterpretation)
open DY
open scoped DY.Libsignal.Composed
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent RunEvent CliEvent)
open DY.Libsignal.PQXDH
  (PQXDHState PQXDHEvent HandshakeKeys agree bobAgreement isCanonicalKey errToOption)
open DY.Libsignal.TripleRatchet
  (TRState TREvent TRSignalMsg RecvChain parseTrSignalMsg computeMac trMsgKeys
   kdfCk createChain findRecvChain setRecvChain consumeMessageKey spqrB2A maxReceiverChains)
open DY.Libsignal.Composed (ComposedEvent reachability)
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch NextEventCollides CollisionAfterExplainedPrefix
   ReadCollisionCliClassical)
open Symbolic.Swarm.CREF (b1_setupTr4)
open Symbolic.Swarm.CREF.TR (setupTrace_reachable)
open Symbolic.Swarm.CREF.TR.FreshSigma
  (StampsLt TraceEntriesLt MemoStampsLt stampsLt_rand_of_lt stampsLt_dhPk stampsLt_dh_pack
   stampsLt_dhPk_pack stampsLt_kdf_pack stampsLt_trunc_pack stampsLt_spqrInit stampsLt_spqrParams
   stampsLt_spqrRecv stampsLt_parseTrSignalMsg stampsLt_bobAgreement attackerKnows_stampsLt
   traceEntriesLt_of_reachable traceEntriesLt_at?_net)
open Symbolic.Swarm.COMPOSED.CompTrace (baseAttackerKnows_append_net)
open Symbolic.Proofs.Swarm.UA.Defs (SchedFits callsOf flatEvents flatEvent flatEntry flatExit runOk)
open Symbolic.Proofs.Swarm.UA.ClassicalBridge (BreakFree breakFree_nil explainsClassical_of)
open Symbolic.Proofs.Swarm.UA.XlateSteps (runSteps_reachable invisible_eq_network network_preCond)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (Runs rnd NetE EvP StP StT aliceTr aliceTrOpt ratchetState)
open Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt
  (iniPrefixStateSecretsInvAt_of_matchedPrefix_ini memoInjGt_prefixTerms_of_matchedPrefix_ini_hooks)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose
open Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt (not_pt_collision_of_ne_bytes)
open Symbolic.BugInjection.Proofs.Common443.CliEventBridge
  (breakFree_cons_run not_collisionAfterExplainedPrefix_of_splits not_nextEventCollidesClassical_init
   not_nextEventCollidesClassical_send not_readCollisionCliClassical_of_no_recv
   bobDoneBaseKeys_nil_of_matchesEventsClassical_no_recv runMatches_filter_send_send)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Gamma7003
  (step_network_next runSteps_invisible_at?_trState runSteps_invisible_at?_pqxdhState
   runSteps_invisible_getEventAt_pqxdh runSteps_invisible_bobDoneBaseKeys runSteps_invisible_length_le)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003
  (if_neg' stepsWF_append matchesEventsAt_run_exit0_inv length_append_eq
   at?_append_same_eq at?_append_other_eq setupTr4_pqxdhEvent_eq setupTr4_trState_none
   setupTr4_bobDone_nil encTrCl messageEncrypt_pin_aux)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003B
  (bobTr0 aliceTr_bobDone_eq encTrCl_bobDone_eq aliceTr_pqxdhState_eq encTrCl_pqxdhState_eq
   encTrCl_pqxdhEvent_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceState7003
  (bobTr0_bobDone_mem NoSkippedKeys noSkippedKeys_setupTr4 noSkippedKeys_runSteps_invisible
   noSkippedKeys_aliceTr noSkippedKeys_encTrCl noSkippedKeys_bobTr0 aliceTr_trState_eq
   encTrCl_trState_eq bobTr0_trState_eq aliceTr_pqxdhEvent_eq not_messageDecryptSkipped_of_noSkippedKeys)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.StepPin7003Kit
  (setupTrace_eq_b1 setupTr4_length consumeMessageKey_zero_eq step0_aliceStart_core
   step2_bobStart_core messageDecrypt_inv_gen)

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-! ## 1. Call 1 (`ev1_m1`, 20-Byte Plaintext `< 32`) Non-Collision -/

private def ev0RngEvents : List MachineEvent :=
  (CliCoinSplit.initiateDrawsOfCoins coins0Bytes).map MachineEvent.rng

private theorem ev0_bytes_facts :
    coins0Bytes.length = 192 ∧ bun0Bytes[4]? ≠ some 1#8 ∧
    (coins0Bytes.take 32).length = 32 ∧ ((coins0Bytes.drop 160).take 32).length = 32 ∧
    DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte bun0Bytes = some 0#8 := by
  decide +kernel

private theorem ev0RngEvents_kind : ∀ e ∈ ev0RngEvents, eventKind e = .rng := by
  intro e he; obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; rfl

theorem not_collisionAfterExplainedPrefix_ev0_ev1_m1_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r) :
    ¬ CollisionAfterExplainedPrefix interp r S [.run ev0, .run ev1_m1] := by
  refine not_collisionAfterExplainedPrefix_of_splits
    (breakFree_cons_run _ (breakFree_cons_run _ breakFree_nil)) fun evs₁ ev evs₂ g ss vis hevs hex => ?_
  have hlen1 : ev1_m1.input.length < 32 := by dsimp only [ev1_m1]; rw [pt1M1Raw_eq]; decide +kernel
  rcases evs₁ with _ | ⟨_, _ | ⟨_, _⟩⟩
  · simp only [List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hevs
    rcases hevs with ⟨rfl, _⟩; exact not_nextEventCollidesClassical_init rfl
  · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hevs
    rcases hevs with ⟨rfl, rfl, _⟩
    have hnrc₁ : ¬ ReadCollisionCliClassical interp r S g ss [.run ev0] :=
      not_readCollisionCliClassical_of_no_recv fun _ _ h ⟨_, hcmd⟩ _ => by
        rw [List.mem_singleton] at h; injection h with h'; subst h'; cases hcmd
    have hsf : SchedFits (callsOf [.run ev0]) ["alice"] (fun _ => true) := by
      rw [show callsOf [.run ev0] = [("alice", true)] from rfl]
      refine ⟨by decide, fun k p b h => ?_⟩
      rcases k with _ | k <;> simp at h; obtain ⟨rfl, rfl⟩ := h; rfl
    refine not_nextEventCollidesClassical_send hwf hsf hex hnrc₁ rfl fun τ ms hex_cli _ hnb hbme hmcol => ?_
    rw [show flatEvents [.run ev0] = [.recv bun0Bytes, .rng coins0Bytes] by
      dsimp only [flatEvents, flatEvent, flatEntry, flatExit, runOk, ev0]
      rw [bun0Raw_eq, coins0Raw_eq, out0Raw_eq]; rfl] at hex_cli
    obtain ⟨rfl, hex_hw⟩ := CliCoinSplit.init_exit0_cut_eq rfl ev0_bytes_facts.1 hex_cli
    change ExplainsMoves interp r S ["alice"] (fun _ => true) g ms (.recv bun0Bytes :: ev0RngEvents) at hex_hw
    have hem : EventMatchesEntry interp r S g (.pt ev1_m1.input) (ptEntryOfNextEncrypt r ms) :=
      ⟨rfl, by simpa [EventMatchesEntry, BytesMatchEntry, ptEntryAt, ptEntryOfNextEncrypt, eventBytes] using hbme⟩
    refine (not_pt_collision_of_ne_bytes hem fun t ht x hx hinj hval_eq => ?_)
      (by simpa [MemoCollisionOn, ptEntryAt, ptEntryOfNextEncrypt] using hmcol)
    have hlen_ev0 : ev0RngEvents.length = 34 := by
      simpa [ev0RngEvents] using congrArg List.length (CliCoinSplit.initiateDrawsOfCoins_lengths ev0_bytes_facts.1)
    have hinv := iniPrefixStateSecretsInvAt_of_matchedPrefix_ini hwf hnb hex_hw.1
      hlen_ev0 ev0RngEvents_kind ev0_bytes_facts.2.1
    have htake1 : ∀ e ∈ ev0RngEvents.take 1, ev1_m1.input.length < (Census443Defs.eventBytes e).length := fun e he => by
      have ht : e ∈ [MachineEvent.rng (coins0Bytes.take 32)] := he
      rw [List.mem_singleton] at ht; subst ht; exact ev0_bytes_facts.2.2.1 ▸ hlen1
    have hdrop33 : ∀ e ∈ ev0RngEvents.drop 33, ev1_m1.input.length < (Census443Defs.eventBytes e).length := fun e he => by
      have hd : ev0RngEvents.drop 33 = [MachineEvent.rng ((coins0Bytes.drop 160).take 32)] := by
        unfold ev0RngEvents CliCoinSplit.initiateDrawsOfCoins; rw [← List.map_drop]
        rw [List.drop_left' (by simp : ([coins0Bytes.take 32] ++
          (List.range 32).map fun j => (coins0Bytes.drop (32 + 4 * j)).take 4).length = 33)]; rfl
      rw [hd, List.mem_singleton] at he; subst he; exact ev0_bytes_facts.2.2.2.1 ▸ hlen1
    have hgt := memoInjGt_prefixTerms_of_matchedPrefix_ini_hooks hc.1 hReal hwf hex_hw.1 hinv hlen1
      ev0RngEvents_kind htake1 hdrop33 t ht x hx hinj
    rw [hval_eq] at hgt; exact Nat.lt_irrefl _ hgt
  · simp at hevs

theorem not_nextEventCollides_ev1_m1_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r) (hex : Explains interp r S g ss vis [.run ev0]) :
    ¬ NextEventCollides interp r S g ss vis [.run ev0] ev1_m1 := fun hnext =>
  not_collisionAfterExplainedPrefix_ev0_ev1_m1_real hc hReal hwf ⟨[.run ev0], ev1_m1, [], g, ss, vis, rfl, hex, hnext⟩

/-! ## 2. Prefix Invariants Across `[ev0, ev1_m1]` and `[ev0, ev1_m1, ev2_m1]` -/

theorem bobDone_nil_of_explains_m1_2_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hNe : r.alice ≠ r.bob) (hex : Explains interp r S g ss vis [.run ev0, .run ev1_m1]) :
    bobDoneBaseKeys (runTrace r ss) = [] := by
  have hex_cl := explainsClassical_of hex (breakFree_cons_run _ (breakFree_cons_run _ breakFree_nil))
  refine bobDoneBaseKeys_nil_of_matchesEventsClassical_no_recv hNe hex_cl.2.2.2 fun _ _ hmem ⟨_, hcmd⟩ _ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with heq | heq <;> (injection heq with heq'; subst heq'; cases hcmd)

private theorem out1M1_parse_inv_real :
    ∃ p, parsePreKeyWire out1M1Bytes = some p ∧ p.message = msg1M1Bytes ∧
      msg1M1Bytes.take (msg1M1Bytes.length - 8) = wire1M1Bytes ∧
      msg1M1Bytes.drop (msg1M1Bytes.length - 8) = mac1M1Bytes ∧ p.inner.counter = 0 := by
  have h := checkPreKey7003_m1; unfold checkPreKey7003 at h
  cases hp : parsePreKeyWire out1M1Bytes <;> rw [hp] at h
  · cases h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, rfl, h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.2⟩

private theorem msg1M1_tryFrom_cnt0_real :
    ∃ m : CryptoGames.LibsignalSession.SignalMessage,
      CryptoGames.LibsignalSession.SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec msg1M1Bytes = .ok m ∧ m.counter = 0 := by
  have h : (match CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec msg1M1Bytes with
    | .ok m => decide (m.counter = 0) | .error _ => false) = true := by decide +kernel
  cases htry : CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec msg1M1Bytes <;> rw [htry] at h
  · cases h
  · exact ⟨_, rfl, of_decide_eq_true h⟩

private abbrev ThreeStepsOutReal (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ss : List Step) (restEvs : List CliEvent) : Prop :=
  ∃ tr₂ trB p ek₂ ct₂ keys₂ msg₂ seed₂ pq₂ m₂ key₂ st'₂ stB₁ c₂ c'₂ ss₃ vs₃ initIds₃,
    trB = bobTr0 tr₂ ek₂ ct₂ keys₂ msg₂ seed₂ pq₂ m₂ key₂ st'₂ stB₁ c₂ ∧
    runTrace r ss = runSteps ss₃ trB ∧ MatchesEventsAt interp r S g initIds₃ trB ss₃ restEvs vs₃ ∧
    StepsWF ss₃ trB ∧ parsePreKeyWire out1M1Bytes = some p ∧ p.baseKey.take 33 = ecKey (gamma interp S g ek₂) ∧
    NoSkippedKeys trB ∧ ek₂ ∈ bobDoneBaseKeys trB ∧
    (∀ i st, trB.at? i = some (StT "bob" st) → i = tr₂.length + 8 ∧ st = stB₁) ∧
    stB₁.dhs = randTerm tr₂.length 32 ∧ stB₁.recv = [c'₂] ∧ c'₂.index = 1 ∧
    (∀ b, trB.BaseAttackerKnows b → StampsLt interp S g tr₂.length b) ∧
    (∀ j m, (trB.at? j : Option DY.Network.ExecEntryT) = some (NetE m) → StampsLt interp S g tr₂.length m)

private theorem runSteps_append_eq : ∀ (a b : List Step) (tr : ExecTrace),
    runSteps (a ++ b) tr = runSteps b (runSteps a tr)
  | [], _, _ => rfl
  | s :: a, b, tr => runSteps_append_eq a b (s.next tr)

private theorem unpack_m1_3_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {restEvs : List CliEvent}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false)
    (hex : Explains interp r S g ss vis (.run ev0 :: .run ev1_m1 :: .run ev2_m1 :: restEvs)) :
    ThreeStepsOutReal interp r S g ss restEvs := by
  obtain ⟨_, _, ⟨_, _, hswf, _⟩, hm⟩ := hex
  have hst_eq := setupTrace_eq_b1 ha hb hopk
  obtain ⟨pre₀, s₀, ss₁, v₀, vs₁, rfl, rfl, hinv₀, hrm₀, hm₁⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev0.exit = some (0, out0Raw)) hm
  obtain ⟨hswf_pre₀, hpre_s₀, _, hswf₁⟩ := (stepsWF_append pre₀ (s₀ :: ss₁) (setupTrace r)).mp hswf
  obtain ⟨spkPk, _, pqPk, _, hs₀_next, _, _, _⟩ :=
    step0_aliceStart_core hb hst_eq hinv₀ rfl rfl (by dsimp only [ev0]; rw [out0Raw_eq]; rfl)
      (by dsimp only [ev0]; rw [bun0Raw_eq]; exact ev0_bytes_facts.2.2.2.2) hrm₀
  set tr₀ := runSteps pre₀ (setupTrace r)
  set trA := aliceTr tr₀ "alice" "bob" (randTerm 0 32) (DY.DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk
  obtain ⟨pre₁, s₁, ss₂, v₁, vs₂, rfl, rfl, hinv₁, hrm₁, hm₂⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev1_m1.exit = some (0, out1M1Raw)) hm₁
  rw [hs₀_next] at hswf₁ hrm₁ hm₂
  obtain ⟨hswf_pre₁, hpre_s₁, hlok_s₁, hswf₂⟩ := (stepsWF_append pre₁ (s₁ :: ss₂) trA).mp hswf₁
  obtain ⟨stH₁, cl₁, pqH₁, _, hs₁_eq, _, _, _⟩ := runMatches_filter_send_send rfl hrm₁
  change s₁ = .messageEncrypt "alice" stH₁ cl₁ pqH₁ at hs₁_eq; subst hs₁_eq
  obtain ⟨st₁, _, rfl, hs₁_next, _, _, _⟩ := messageEncrypt_pin_aux hlok_s₁ hrm₁.2.2.2.2.1
  set tr₁ := runSteps pre₁ trA; set trE := encTrCl tr₁ "alice" stH₁ st₁ cl₁
  obtain ⟨pre₂, s₂, ss₃, v₂, vs₃, rfl, rfl, hinv₂, hrm₂, hm₃⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev2_m1.exit = some (0, pt1M1Raw)) hm₂
  rw [hs₁_next] at hswf₂ hrm₂ hm₃
  obtain ⟨hswf_pre₂, _, _, hswf₃⟩ := (stepsWF_append pre₂ (s₂ :: ss₃) trE).mp hswf₂
  set tr₂ := runSteps pre₂ trE
  have hreach₂ : tr₂.Reachable reachability :=
    runSteps_reachable pre₂ (hs₁_next ▸ _root_.DY.Trace.Reachable.Step _ hpre_s₁
      (runSteps_reachable pre₁ (hs₀_next ▸ _root_.DY.Trace.Reachable.Step s₀.toInput hpre_s₀
        (runSteps_reachable pre₀ (setupTrace_reachable r) hswf_pre₀)) hswf_pre₁)) hswf_pre₂
  have hlen₂_ge : 22 ≤ tr₂.length := by
    have h0 : 22 ≤ tr₀.length := by
      have h : (setupTrace r).length ≤ tr₀.length := runSteps_invisible_length_le hinv₀ (setupTrace r)
      have hlen : (setupTrace r).length = 22 := by rw [hst_eq, setupTr4_length]
      omega
    have hA : tr₀.length ≤ trA.length := by simp only [trA, aliceTr, aliceTrOpt, length_append_eq]; omega
    have h1 : trA.length ≤ tr₁.length := runSteps_invisible_length_le hinv₁ trA
    have hE : tr₁.length ≤ trE.length := by simp only [trE, encTrCl, length_append_eq]; omega
    have h2 : trE.length ≤ tr₂.length := runSteps_invisible_length_le hinv₂ trE
    omega
  have htr₂_bobDone : bobDoneBaseKeys tr₂ = [] := by
    dsimp only [tr₂, trE, tr₁, trA, tr₀]
    rw [runSteps_invisible_bobDoneBaseKeys hinv₂, encTrCl_bobDone_eq,
        runSteps_invisible_bobDoneBaseKeys hinv₁, aliceTr_bobDone_eq,
        runSteps_invisible_bobDoneBaseKeys hinv₀, hst_eq, setupTr4_bobDone_nil]
  have htr₂_pqState : ∀ i, (tr₂.at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState))) =
      (b1_setupTr4 "alice" "bob").at? i := fun i => by
    dsimp only [tr₂, trE, tr₁, trA, tr₀]
    rw [runSteps_invisible_at?_pqxdhState hinv₂, encTrCl_pqxdhState_eq,
        runSteps_invisible_at?_pqxdhState hinv₁, aliceTr_pqxdhState_eq,
        runSteps_invisible_at?_pqxdhState hinv₀, hst_eq]
  have htr₂_regA : ∀ i ik vk hon,
      (tr₂.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
        some (EvP (.IdentityRegistered "alice" ik vk hon)) → ik = DY.DiffieHellman.dhPk (randTerm 0 32) := by
    intro i ik vk hon hat
    have hget : tr₂.getEventAt PQXDHEvent i = some (.IdentityRegistered "alice" ik vk hon) := by
      rw [DY.Trace.getEventAt_eq_1, hat]
    dsimp only [tr₂, trE, tr₁, trA, tr₀] at hget
    rw [runSteps_invisible_getEventAt_pqxdh hinv₂, DY.Trace.getEventAt_eq_1, encTrCl_pqxdhEvent_eq,
        ← DY.Trace.getEventAt_eq_1, runSteps_invisible_getEventAt_pqxdh hinv₁, DY.Trace.getEventAt_eq_1,
        aliceTr_pqxdhEvent_eq] at hget
    by_cases hiA : i = (runSteps pre₀ (setupTrace r)).length + 5
    · simp [hiA, EvP] at hget
    · rw [if_neg' hiA, ← DY.Trace.getEventAt_eq_1, runSteps_invisible_getEventAt_pqxdh hinv₀, hst_eq,
          DY.Trace.getEventAt_eq_1, setupTr4_pqxdhEvent_eq] at hget
      by_cases h18 : i = 18 <;> simp [h18, EvP] at hget
      by_cases h12 : i = 12 <;> simp [h12, EvP] at hget
      by_cases h6 : i = 6 <;> simp [h6, EvP] at hget
      by_cases h1 : i = 1 <;> simp [h1, EvP] at hget; exact hget.1.symm
  have hno_bob_tr₂ : ∀ i st, tr₂.at? i ≠ some (StT "bob" st) := fun i st hat => by
    dsimp only [tr₂, trE, tr₁, trA, tr₀] at hat
    rw [runSteps_invisible_at?_trState hinv₂, encTrCl_trState_eq] at hat
    split at hat; · simp [StT] at hat
    · rw [runSteps_invisible_at?_trState hinv₁, aliceTr_trState_eq] at hat
      split at hat; · simp [StT] at hat
      · rw [runSteps_invisible_at?_trState hinv₀, hst_eq, setupTr4_trState_none] at hat; cases hat
  have hnoSk₂ : NoSkippedKeys tr₂ :=
    noSkippedKeys_runSteps_invisible hinv₂ (noSkippedKeys_encTrCl (noSkippedKeys_runSteps_invisible hinv₁
      (noSkippedKeys_aliceTr (noSkippedKeys_runSteps_invisible hinv₀ (hst_eq ▸ noSkippedKeys_setupTr4)))))
  obtain ⟨p, hp_parse, _, _, _, hp_cnt⟩ := out1M1_parse_inv_real
  obtain ⟨ek₂, ct₂, keys₂, t₂, msg₂, seed₂, pq₂, m₂, key₂, spqr'₂, st'₂, stB₁, c₂, c'₂,
    mh, spqrIdx, hp_ek, hs₂_next, hat_ek, hat_ct, hat_msg, hparse₂, hagree,
    hspqr_st'₂, hrecv₂, hdhs_stB₁, hrecv_stB₁, hc'₂_idx⟩ :=
    step2_bobStart_core ha htr₂_bobDone htr₂_pqState htr₂_regA rfl rfl
      (by dsimp only [ev2_m1]; rw [out1M1Raw_eq]; exact hp_parse) hp_cnt hrm₂
  rw [hs₂_next] at hswf₃ hm₃
  set trB := bobTr0 tr₂ ek₂ ct₂ keys₂ msg₂ seed₂ pq₂ m₂ key₂ st'₂ stB₁ c₂
  have htr₂_lt : TraceEntriesLt interp S g tr₂.length tr₂ :=
    traceEntriesLt_of_reachable interp S g tr₂.length hreach₂ (Nat.le_refl _)
  have hkey₂_lt : StampsLt interp S g tr₂.length key₂ := by
    have hpqr_lt := (stampsLt_bobAgreement (stampsLt_rand_of_lt interp S g 32 (by omega))
      (stampsLt_rand_of_lt interp S g 32 (by omega)) (stampsLt_rand_of_lt interp S g 64 (by omega))
      (fun _ h => by cases h) (stampsLt_dhPk (stampsLt_rand_of_lt interp S g 32 (by omega)))
      (traceEntriesLt_at?_net htr₂_lt hat_ek) (traceEntriesLt_at?_net htr₂_lt hat_ct) hagree).2.2
    exact (stampsLt_spqrRecv (hspqr_st'₂ ▸ stampsLt_spqrInit hpqr_lt (stampsLt_spqrParams interp S g tr₂.length .b2a))
      (stampsLt_parseTrSignalMsg (traceEntriesLt_at?_net htr₂_lt hat_msg) hparse₂).2.2.2.2 hrecv₂).2
  refine ⟨tr₂, trB, p, ek₂, ct₂, keys₂, msg₂, seed₂, pq₂, m₂, key₂, st'₂, stB₁, c₂, c'₂,
    ss₃, vs₃, _, rfl, ?_, hm₃, hswf₃, hp_parse, hp_ek, noSkippedKeys_bobTr0 hnoSk₂,
    bobTr0_bobDone_mem .., fun i st hat => ?_, hdhs_stB₁, hrecv_stB₁, hc'₂_idx, fun b hb => ?_, fun j m hat => ?_⟩
  · unfold runTrace; simp only [runSteps_append_eq, runSteps, tr₀, hs₀_next, trA, tr₁, hs₁_next, trE, tr₂, hs₂_next, trB]
  · dsimp only [trB] at hat; rw [bobTr0_trState_eq] at hat
    split at hat
    · next hi => injection hat with h1; injection h1 with h2; injection h2 with _ hst; exact ⟨hi, hst.symm⟩
    · exact False.elim (hno_bob_tr₂ i st hat)
  · dsimp only [trB, bobTr0] at hb
    rw [Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_trSt,
        Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_trEv,
        Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_trEv,
        Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_cEv,
        Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_trEv,
        Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_trEv,
        Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_pqEv,
        Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_net,
        Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_rnd] at hb
    rcases hb with rfl | hb₂; exacts [hkey₂_lt, htr₂_lt.1 b hb₂]
  · dsimp only [trB, bobTr0] at hat
    repeat rw [at?_append_other_eq (E₂ := DY.Network.ExecEntryT) rfl] at hat
    rw [at?_append_same_eq (fun _ => rfl)] at hat; simp only [length_append_eq] at hat
    split at hat
    · injection hat with h1; injection h1 with hm; subst hm; exact hkey₂_lt
    · rw [at?_append_other_eq (E₂ := DY.Network.ExecEntryT) rfl] at hat; exact traceEntriesLt_at?_net htr₂_lt hat

theorem knownBaseKeyOn_of_explains_m1_3_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1_m1, .run ev2_m1]) :
    ∀ p, parsePreKeyWire out1M1Raw = some p → KnownBaseKeyOn interp S g (runTrace r ss) p := by
  obtain ⟨_, _, p₀, ek₂, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrun_eq, hm₃, _, hp₀, hp_ek,
    _, hek_mem, _, _, _, _, _, _⟩ := unpack_m1_3_real ha hb hopk hex
  intro p hp; cases hm₃ with
  | nil hinv₃ =>
    rw [out1M1Raw_eq] at hp; cases hp.symm.trans hp₀
    exact ⟨ek₂, by rw [hrun_eq, runSteps_invisible_bobDoneBaseKeys hinv₃]; exact hek_mem, hp_ek⟩

/-! ## 3. Whole-Trace `not_explains_m1_real` -/

private theorem runSteps_invisible_net_stampsLt
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} :
    ∀ {pre : List Step} {tr : ExecTrace},
      (∀ x ∈ pre, x.cls = .invisible) → StepsWF pre tr →
      (∀ b, tr.BaseAttackerKnows b → StampsLt interp S g ts b) →
      (∀ j m, (tr.at? j : Option DY.Network.ExecEntryT) = some (NetE m) → StampsLt interp S g ts m) →
      ∀ j m, ((runSteps pre tr).at? j : Option DY.Network.ExecEntryT) = some (NetE m) → StampsLt interp S g ts m
  | [], _, _, _, _, hnet, j, m, hat => hnet j m hat
  | s :: pre, tr, hinv, ⟨hpre, _, hswf⟩, hbase, hnet, j, m, hat => by
    obtain ⟨msg, rfl⟩ := invisible_eq_network (hinv s List.mem_cons_self)
    have hmsg_lt : StampsLt interp S g ts msg := attackerKnows_stampsLt hbase (by rwa [network_preCond] at hpre)
    dsimp only [runSteps] at hat; rw [step_network_next] at hat hswf
    refine runSteps_invisible_net_stampsLt (fun x hx => hinv x (List.mem_cons_of_mem _ hx)) hswf
      (fun b hb => ((baseAttackerKnows_append_net tr msg b).mp hb).elim (· ▸ hmsg_lt) (hbase b))
      (fun k w hk => by
        rw [at?_append_same_eq (fun _ => rfl)] at hk
        split at hk
        · injection hk with h1; injection h1 with hw; subst hw; exact hmsg_lt
        · exact hnet k w hk) j m hat

section UnsealedStampsContradiction
unseal DY.Bytes

private theorem stampsLt_dhs_of_ratchet_mac {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} {pq rk pk dhs peerIk myIk wire : DY.Bytes}
    (h : StampsLt interp S g ts (computeMac (trMsgKeys pq (kdfCk (createChain rk pk dhs).2).2).macKey peerIk myIk wire)) :
    StampsLt interp S g ts dhs := by
  have h1 := ((stampsLt_kdf_pack interp S g ts ⟨_, _⟩).mp ((stampsLt_trunc_pack interp S g ts ⟨_⟩).mp h)).1
  have h2 := ((stampsLt_kdf_pack interp S g ts ⟨_, _⟩).mp ((stampsLt_kdf_pack interp S g ts ⟨_, _⟩).mp h1).1).2
  have h3 := ((stampsLt_kdf_pack interp S g ts ⟨_, _⟩).mp h2).1
  have h4 := ((stampsLt_kdf_pack interp S g ts ⟨_, _⟩).mp ((stampsLt_kdf_pack interp S g ts ⟨_, _⟩).mp h3).1).2
  dsimp only [agree, DY.X25519.agree] at h4; dsimp [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh] at h4
  split at h4
  · next sk2 _ =>
    split at h4
    · exact ((stampsLt_dh_pack interp S g ts ⟨({ sk := sk2 } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack, dhs⟩).mp h4).2
    · exact (stampsLt_dhPk_pack interp S g ts ⟨dhs⟩).mp
        ((stampsLt_dh_pack interp S g ts ⟨({ sk := dhs } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack, sk2⟩).mp h4).1
  · exact ((stampsLt_dh_pack interp S g ts ⟨_, dhs⟩).mp h4).2

private theorem not_stampsLt_randTerm_32_self (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) : ¬ StampsLt interp S g ts (randTerm ts 32) := by
  unfold StampsLt gamma' randTerm
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)]
  dsimp only [concretizeRandom, node, MemoStampsLt]
  intro h
  exact Nat.lt_irrefl ts (h (({ timestamp := ts, size := 32 } : DY.Random.Random DY.Bytes).pack)
    (({ timestamp := ts, size := 32 } : DY.Random.Random DY.Bytes).pack) (g.σ ts 32)
    ⟨ts, 32⟩ (by simp) (DY.BytesView.view_pack ({ timestamp := ts, size := 32 } : DY.Random.Random DY.Bytes)))

end UnsealedStampsContradiction

theorem not_explains_m1_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    ¬ Explains interp r S g ss vis m1Events := by
  intro hex
  obtain ⟨tr₂, trB, p, ek₂, _, _, _, _, _, _, _, _, stB₁, _, c'₂, ss₃, _, _, _, _, hm₃, hswf₃,
    hp_parse, hp_ek, hnoSkB, hek_mem, hbob_stB, hdhs_stB₁, hrecv_stB₁, hc'₂_idx, htrB_base, htrB_net⟩ :=
    unpack_m1_3_real ha hb hopk hex
  obtain ⟨pre₃, s₃, ss₄, _, _, rfl, rfl, hinv₃, hrm₃, _⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev3_m1.exit = some (0, pt1M1Raw)) hm₃
  obtain ⟨hswf_pre₃, _⟩ := (stepsWF_append pre₃ (s₃ :: ss₄) trB).mp hswf₃
  set tr₃ := runSteps pre₃ trB
  have hp_raw : parsePreKeyWire ev3_m1.input = some p := by dsimp only [ev3_m1]; rw [out1M1Raw_eq]; exact hp_parse
  cases s₃ with
  | bobStart _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpf₃⟩ := hrm₃
    exact hpf₃ p hp_raw ⟨ek₂, by rw [runSteps_invisible_bobDoneBaseKeys hinv₃]; exact hek_mem, hp_ek.symm⟩
  | messageDecryptSkipped _ _ _ _ _ _ =>
    exact not_messageDecryptSkipped_of_noSkippedKeys (noSkippedKeys_runSteps_invisible hinv₃ hnoSkB) hrm₃.2.2.2.2.1
  | messageDecrypt me stH msgH pqH idx =>
    obtain ⟨st, raw, msg, hme, hat_st, hat_msg, hparse, hrf, hcases⟩ := messageDecrypt_inv_gen hrm₃
    subst me; rw [runSteps_invisible_at?_trState hinv₃] at hat_st
    obtain ⟨_, hst_eq⟩ := hbob_stB stH st hat_st; subst st
    rw [show runWrapped ev3_m1 = true by dsimp only [runWrapped, ev3_m1]; rw [out1M1Raw_eq]; decide +kernel] at hrf
    dsimp only [ReadsFaithfully] at hrf
    obtain ⟨_, _, _, hmsg_f⟩ := hrf p hp_raw
    obtain ⟨_, _, _, hm_inner⟩ := hmsg_f msg hparse
    obtain ⟨m_in, hm_try, hm_cnt⟩ := msg1M1_tryFrom_cnt0_real
    have hp_msg' : p.message = msg1M1Bytes := by
      obtain ⟨p', hp', hpm', _, _, _⟩ := out1M1_parse_inv_real; cases hp_parse.symm.trans hp'; exact hpm'
    obtain ⟨_, _, _, hcnt_eq, _⟩ := hm_inner m_in (hp_msg' ▸ hm_try)
    have hcnt₀ : msg.counter = 0 := by
      rw [hm_cnt] at hcnt_eq; exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hcnt_eq)
    rcases hcases with ⟨c, seed, c', pq, hfind, hcons, _⟩ | ⟨st', c, seed, c', pq, _, hrs, hcons, hmac⟩
    · rw [hrecv_stB₁] at hfind; dsimp only [findRecvChain, List.find?] at hfind
      split at hfind <;> cases hfind
      unfold consumeMessageKey at hcons; rw [hcnt₀, hc'₂_idx] at hcons
      simp [show (0 : UInt32) < 1 by decide] at hcons
    · have hc_eq : c = (ratchetState stB₁ msg.ratchetKey (rnd tr₃.length 32)).2 := (Prod.mk.inj hrs.symm).2
      have hseed_eq := (Prod.mk.inj (consumeMessageKey_zero_eq (by rw [hc_eq]; rfl) hcnt₀ hcons)).1
      have hmac_lt := (stampsLt_parseTrSignalMsg
        (runSteps_invisible_net_stampsLt hinv₃ hswf_pre₃ htrB_base htrB_net msgH raw hat_msg) hparse).2.1
      rw [hmac, hseed_eq, show c.chainKey = (createChain stB₁.rk msg.ratchetKey stB₁.dhs).2 by rw [hc_eq]; rfl,
          hdhs_stB₁] at hmac_lt
      exact not_stampsLt_randTerm_32_self interp S g tr₂.length (stampsLt_dhs_of_ratchet_mac hmac_lt)
  | _ => exact absurd hrm₃.2.2.1 (by simp [Step.FitsCmd, ev3_m1])

end Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted
