/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredTraceExplanation -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TRView -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.Refinement.Composed.Cli.OldShape
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.GammaBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.Leaks
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.SharedLowHelpers
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Whisper Receive Decrypt Step Algebra

Proves `ModelRun`, `MatchedPrefix`, and visibility step lemmas for `Move.attackerSend`,
`Move.decryptSkipped`, and `Move.decrypt` over the composed Triple Ratchet model.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF.TR.RecvCol

cref_open

/-- Every valid representation `t` of `body` across all ghosts `g' ∈ PrefixGhosts` exhibits
`RecvCollision` on `.recv`. -/
def TRRecvAllCollide (interpretation : CryptoProofLib.Refinement.ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (who : List Participant)
    (g : Ghost) (ms₁ : List Move) (τ₁ : List MachineEvent) (body : HwBytes) : Prop :=
  (∃ t, t ∈ recvRepresentations interpretation r₀ S g ms₁ body) ∧
  ∀ g' ∈ PrefixGhosts interpretation r₀ S who g ms₁ τ₁,
    ∀ t ∈ recvRepresentations interpretation r₀ S g' ms₁ body,
      RecvCollision interpretation r₀ S g' ms₁ t

end Symbolic.Swarm.CREF.TR.RecvCol

namespace Symbolic.Swarm.CREF.TR.RecvDec

open DY.TraceEntryHas (proj)

cref_open
open DY.Libsignal.TripleRatchet (SessionInfo RecvChain findRecvChain setRecvChain recvChainFor
  consumeMessageKey kdfCk chainKeyAt computeMac messageVersion x25519LowOrder createChain
  maxReceiverChains TRState TREvent TRSignalMsg parseTrSignalMsg isCurrentSnapshot
  skippedKeyUsedB trMsgKeys logSkippedKeys receiveSignalMsg verifyMacAndDecrypt
  ensureReceiverChain dhRatchetStep messageDecrypt messageDecryptSkipped
  logMessageKeyAndStore guardTrace)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.PQXDH (PQXDHEvent)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.TR

/-! ## `Traceful` and `ExecTrace` Lookup Helpers -/

abbrev StEntry := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)
abbrev TREntry := DY.ProtocolEvent.ExecEntryT TREvent
abbrev PQEntry := DY.ProtocolEvent.ExecEntryT PQXDHEvent

theorem run_bind_fst {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) : ((x >>= f).run tr).1 =
      match (x.run tr).1 with | some a => ((f a).run (x.run tr).2.val).1 | none => none :=
  TR.run_bind_fst x f tr

theorem run_bind_snd {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) : ((x >>= f).run tr).2.val =
      match (x.run tr).1 with | some a => ((f a).run (x.run tr).2.val).2.val | none => (x.run tr).2.val :=
  TR.run_bind_snd x f tr

theorem getLocalState_fst (me : Participant) (stH : Nat) (tr : ExecTrace) :
    ((PersistentLocalState.getLocalState me stH : Traceful TRState).run tr).1 =
      match (tr.at? stH : Option StEntry) with
      | some ⟨⟨p, st⟩⟩ => if p = me then some st else none | none => none :=
  TR.getLocalState_fst me stH tr

export Symbolic.Swarm.CREF.TR.RecvCol (TRRecvAllCollide)

theorem run_bind_pure_val {α : Type} (m : Traceful α) (tr : ExecTrace) :
    (((m >>= fun _ => (pure () : Traceful Unit))).run tr).2.val = (m.run tr).2.val := by
  rw [Traceful.run_bind]; rcases m.run tr with ⟨_ | _, _⟩ <;> (simp -failIfUnchanged only [DY.Traceful.run_eq_1]; try rfl)

private theorem attackerSend_next_eq (tr : ExecTrace) (t : DY.Bytes) :
    (Move.attackerSend t).next tr = tr.append (⟨t⟩ : Network.ExecEntryT) := by
  unfold Move.next Move.act
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]

theorem getLocalState_snd (me : Participant) (stH : Nat) (tr : ExecTrace) :
    ((PersistentLocalState.getLocalState me stH : Traceful TRState).run tr).2.val = tr :=
  TR.getLocalState_snd me stH tr

theorem forall₂_append {α β : Type} {R : α → β → Prop} {l₁ l₁' : List α} {l₂ l₂' : List β}
    (h1 : List.Forall₂ R l₁ l₂) (h2 : List.Forall₂ R l₁' l₂') :
    List.Forall₂ R (l₁ ++ l₁') (l₂ ++ l₂') :=
  TR.forall₂_append h1 h2

theorem at?_append_of_lt {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) {i : Nat} (hi : i < tr.length) :
    ((tr.append e).at? i : Option E2) = (tr.at? i : Option E2) :=
  at?_append_lt tr e hi

theorem at?_eq_none_of_le {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) {i : Nat}
    (hi : tr.length ≤ i) : (tr.at? i : Option E) = none :=
  at?_ge_length tr hi

theorem trace_snoc_at_length {Entry : Type} (tr : DY.Trace Entry) (x : Entry)
    (h : tr.length < (tr.snoc x).length) : (tr.snoc x).at tr.length h = x := by
  simp only [DY.Trace.at_eq_2, ↓reduceDIte]

theorem trace_append_at_length {Entry E1 : Type} [DY.TraceEntryHas E1 Entry]
    (tr : DY.Trace Entry) (e : E1) (h : tr.length < (tr.append e).length) :
    (tr.append e).at tr.length h = DY.TraceEntryHas.inj e := by
  simp only [DY.Trace.append_eq_1] at h ⊢; exact trace_snoc_at_length tr _ h

theorem at?_append_non_entry {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2] (tr : ExecTrace) (e : E1)
    (hnone : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option E2) = none)
    (i : Nat) : ((tr.append e).at? i : Option E2) = (tr.at? i : Option E2) := by
  by_cases hlt : i < tr.length
  · exact at?_append_lt tr e hlt
  · by_cases heq : i = tr.length
    · subst heq; rw [at?_append_length, hnone, at?_ge_length tr (Nat.le_refl _)]
    · rw [at?_ge_length (tr.append e) (by simp only [length_append']; omega), at?_ge_length tr (by omega)]

theorem isCurrentSnapshot_append_non_st {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
    (hnone : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option StEntry) = none)
    (stateIdx : Nat) : isCurrentSnapshot (tr.append e) stateIdx = isCurrentSnapshot tr stateIdx := by
  sym_zeta_simp [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?]; rw [at?_append_non_entry tr e hnone]
  rcases h : (tr.at? stateIdx : Option StEntry) with _ | s
  · rfl
  · dsimp only
    have hlt : stateIdx < tr.length := by
      have := Trace.at?_eq_some_implies_length_le (EntryT := StEntry) tr stateIdx; rwa [h] at this
    rw [show (tr.append e).length - (stateIdx + 1) = (tr.length - (stateIdx + 1)) + 1 by rw [length_append']; omega,
      List.range'_concat, show (stateIdx + 1) + 1 * (tr.length - (stateIdx + 1)) = tr.length by omega]
    simp only [List.all_append, List.all_cons, List.all_nil, at?_append_non_entry tr e hnone,
      at?_ge_length tr (Nat.le_refl _), Bool.and_true]

theorem getMessageSentAt_attackerSend (tr : ExecTrace) (t : DY.Bytes) :
    ((Move.attackerSend t).next tr).getMessageSentAt tr.length = some t := by
  rw [attackerSend_next_eq, ← Trace.MessageSentAt_eq_getMessageSentAt, DY.Trace.MessageSentAt_eq_1]
  exact Trace.at?_append tr (⟨t⟩ : Network.ExecEntryT)

theorem getLocalState_attackerSend (me : Participant) (stH : Nat) (tr : ExecTrace) (t : DY.Bytes) :
    ((PersistentLocalState.getLocalState me stH : Traceful TRState).run ((Move.attackerSend t).next tr)).1 =
    ((PersistentLocalState.getLocalState me stH : Traceful TRState).run tr).1 := by
  rw [attackerSend_next_eq, getLocalState_fst, getLocalState_fst,
    at?_append_non_entry tr (⟨t⟩ : Network.ExecEntryT) rfl stH]

/-! ## `ModelRun` and `MatchedPrefix` Step Algebra -/

theorem compromisesCurrentFrom_append (tr : ExecTrace) (ms₁ ms₂ : List Move) :
    compromisesCurrentFrom tr (ms₁ ++ ms₂) =
      (compromisesCurrentFrom tr ms₁ && compromisesCurrentFrom (runMoves ms₁ tr).1 ms₂) :=
  TR.compromisesCurrentFrom_append ms₁ ms₂ tr

theorem ownSaltsFrom_append (tr : ExecTrace) (ms₁ ms₂ : List Move) :
    ownSaltsFrom tr (ms₁ ++ ms₂) = (ownSaltsFrom tr ms₁ && ownSaltsFrom (runMoves ms₁ tr).1 ms₂) :=
  TR.ownSaltsFrom_append ms₁ ms₂ tr

private theorem modelRun_snoc_step {r₀ : ProtocolSetup} {ms₁ : List Move} (m : Move)
    (hrun : ModelRun r₀ ms₁) (hns : m.isSetup = false)
    (hreach : (m.next (runTraceMoves r₀ ms₁)).Reachable reachability)
    (hanch : m.LogsSessionCompletion (runTraceMoves r₀ ms₁))
    (hcc : compromisesCurrentFrom (runTraceMoves r₀ ms₁) [m] = true)
    (hos : ownSaltsFrom (runTraceMoves r₀ ms₁) [m] = true)
    (hpeer : m.MatchesSetupPeer r₀)
    (hsf : ∀ p stIdx k, m.stateLoad? = some (p, stIdx, k) → isCurrentSnapshot (runTraceMoves r₀ ms₁) stIdx = true) :
    ModelRun r₀ (ms₁ ++ [m]) := by
  refine modelRun_snoc_of_old hrun ?_ hpeer (Stage1Wire.stateFaithful_snoc_of_isCurrentSnapshot hrun.2.2.2.2.2.2 hsf)
  rcases hrun with ⟨hlen, hnoSetup, ⟨_, hanc, -⟩, hcomp, hsalts, -, -⟩
  exact ⟨hlen, fun m' hm => (List.mem_append.mp hm).elim (hnoSetup m') fun h => by rw [List.mem_singleton.mp h]; exact hns,
    ⟨by rw [runTrace_snoc]; exact hreach,
      by rw [TR.movesAnchored_append]; exact ⟨hanc, by simpa [MovesAnchored, runTrace_eq] using hanch⟩⟩,
    by rw [compromisesCurrentFrom_append, hcomp, ← runTrace_eq, hcc]; rfl,
    by rw [ownSaltsFrom_append, hsalts, ← runTrace_eq, hos]; rfl⟩

theorem getEventAt_append_non_entry (EventT : Type) [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT EventT)]
    {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
    (hnone : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (ProtocolEvent.ExecEntryT EventT)) = none) (i : Nat) :
    (tr.append e).getEventAt EventT i = tr.getEventAt EventT i := by
  simp only [DY.Trace.getEventAt_eq_1, at?_append_non_entry (E2 := ProtocolEvent.ExecEntryT EventT) tr e hnone i]

theorem getEventAt_eq_none_of_le (EventT : Type) [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT EventT)]
    (tr : ExecTrace) {i : Nat} (hi : tr.length ≤ i) : tr.getEventAt EventT i = none := by
  simp only [DY.Trace.getEventAt_eq_1, at?_ge_length (E2 := ProtocolEvent.ExecEntryT EventT) tr hi]

/-! ## Generic Non-Exposure Extension Algebra -/

private def NoNewExp (tr tr' : ExecTrace) : Prop :=
  (∀ i, tr.length ≤ i → (tr'.at? i : Option PQEntry) = none) ∧
  (∀ i ev, tr.length ≤ i → (tr'.at? i : Option TREntry) = some ⟨ev⟩ → ¬ IsAnyExposureEv ev)

private theorem NoNewExp.refl (tr : ExecTrace) : NoNewExp tr tr :=
  ⟨fun _ hi => at?_ge_length tr hi, fun _ _ hi he => by rw [at?_ge_length tr hi] at he; cases he⟩

private theorem NoNewExp.append_nonTr {E : Type} [ExecTraceTypes.Has E] {tr tr' : ExecTrace}
    (h : NoNewExp tr tr') (e : E)
    (hpq : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option PQEntry) = none)
    (htr : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none) :
    NoNewExp tr (tr'.append e) :=
  ⟨fun i hi => by rw [at?_append_non_entry _ _ hpq]; exact h.1 i hi,
   fun i ev hi he => by rw [at?_append_non_entry _ _ htr] at he; exact h.2 i ev hi he⟩

private theorem NoNewExp.append_tr {tr tr' : ExecTrace} (h : NoNewExp tr tr') (ev : TREvent)
    (hne : ¬ IsAnyExposureEv ev) : NoNewExp tr (tr'.append (⟨ev⟩ : TREntry)) :=
  ⟨fun i hi => by rw [at?_append_non_entry _ _ rfl]; exact h.1 i hi,
   fun i ev' hi he => by
     by_cases hlt : i < tr'.length
     · rw [at?_append_lt _ _ hlt] at he; exact h.2 i ev' hi he
     · by_cases heq : i = tr'.length
       · subst heq; rw [Trace.at?_append] at he; cases he; exact hne
       · rw [at?_ge_length _ (by rw [length_append']; omega)] at he; cases he⟩

private theorem NoNewExp.exposures_eq_nil {tr tr' : ExecTrace} (h : NoNewExp tr tr') :
    exposures tr tr' = [] :=
  CREF.exposures_eq_nil fun j hj => by
    have hlo := (mem_newIndices.mp hj).1
    refine ⟨pqExposureAt_of_getEventAt_none (by rw [DY.Trace.getEventAt_eq_1, h.1 j hlo]), ?_⟩
    unfold trExposureAt; rw [DY.Trace.getEventAt_eq_1]
    rcases hat : (tr'.at? j : Option TREntry) with _ | ⟨⟨ev⟩⟩
    · rfl
    · have hne := h.2 j ev hlo hat
      cases ev <;> first | exact False.elim (hne trivial) | rfl

theorem exposures_attackerSend (tr : ExecTrace) (msg : DY.Bytes) :
    exposures tr ((Move.attackerSend msg).next tr) = [] := by
  rw [attackerSend_next_eq]
  exact ((NoNewExp.refl tr).append_nonTr (⟨msg⟩ : Network.ExecEntryT) rfl rfl).exposures_eq_nil

theorem matchedPrefix_attackerSend {interpretation : ExternInterpretation} {r₀ : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms₁ : List Move} {τ : List MachineEvent}
    {msg : DY.Bytes} (hmp : MatchedPrefix interpretation r₀ S who g ms₁ τ)
    (hm : msg.AttackerKnows (runTraceMoves r₀ ms₁)) :
    MatchedPrefix interpretation r₀ S who g (ms₁ ++ [.attackerSend msg]) τ := by
  have hrun' : ModelRun r₀ (ms₁ ++ [.attackerSend msg]) :=
    modelRun_snoc_step _ hmp.2.1 rfl
      (by rw [Move.next, Move.act, run_bind_pure_val]
          exact (Traceful.PreservesReachability_base Network.reachability reachability msg _ hmp.2.1.2.2.1.1 hm).1)
      trivial rfl rfl trivial fun _ _ _ h => nomatch h
  have hstep := matchedPrefix_snoc_env (evs := []) hmp hrun' rfl rfl
    (fun _ h => nomatch h) (fun v hv => by rw [vis_attackerSend rfl, exposures_attackerSend] at hv; cases hv)
    (by rw [vis_attackerSend rfl, exposures_attackerSend]; exact List.Forall₂.nil)
  rwa [List.append_nil] at hstep

theorem modelRun_snoc_decrypt {r₀ : ProtocolSetup} {ms₁ : List Move}
    (p : Participant) (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool := false)
    (hrun : ModelRun r₀ ms₁) (hcur : isCurrentSnapshot (runTraceMoves r₀ ms₁) stateIdx = true) :
    ModelRun r₀ (ms₁ ++ [.decrypt p stateIdx msgIdx pqIdx spqrMsgIdx wrapped]) :=
  modelRun_snoc_step _ hrun rfl
    (by rw [Move.next, Move.act, run_bind_pure_val]
        exact (Traceful.PreservesReachability_base messageDecrypt.reachability
          reachability (p, stateIdx, msgIdx, pqIdx, spqrMsgIdx) _ hrun.2.2.1.1 hcur).1)
    trivial rfl rfl trivial fun _ _ _ hm => by
      simp only [Move.stateLoad?, Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl, _⟩; exact hcur

theorem modelRun_snoc_decryptSkipped {r₀ : ProtocolSetup} {ms₁ : List Move}
    (p : Participant) (stateIdx msgIdx skIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool := false)
    (hrun : ModelRun r₀ ms₁) (hcur : isCurrentSnapshot (runTraceMoves r₀ ms₁) stateIdx = true) :
    ModelRun r₀ (ms₁ ++ [.decryptSkipped p stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped]) :=
  modelRun_snoc_step _ hrun rfl
    (by rw [Move.next, Move.act, run_bind_pure_val]
        exact (Traceful.PreservesReachability_base messageDecryptSkipped.reachability
          reachability (p, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) _ hrun.2.2.1.1 hcur).1)
    trivial rfl rfl trivial fun _ _ _ hm => by
      simp only [Move.stateLoad?, Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨_, rfl, _⟩; exact hcur

/-! ## `Move.decryptSkipped` and `Move.decrypt` Trace and Visibility Lemmas -/

private theorem logEvent_tr_run (ev : TREvent) (tr : ExecTrace) :
    ((DY.ProtocolEvent.logEvent ev).run tr).1 = some () ∧
      ((DY.ProtocolEvent.logEvent ev).run tr).2.val = tr.append (⟨ev⟩ : TREntry) := by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk, Traceful.run_pure, and_self]

private theorem sendMessage_run (msg : DY.Bytes) (tr : ExecTrace) :
    ((DY.Network.sendMessage msg).run tr).1 = some tr.length ∧
      ((DY.Network.sendMessage msg).run tr).2.val = tr.append (⟨msg⟩ : Network.ExecEntryT) := by
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_mk, and_self]

private theorem logMessageKeyAndStore_run_snd (me : Participant) (s : SessionInfo)
    (dir : DY.Libsignal.TripleRatchet.KeyDir) (seed pqSalt : DY.Bytes) (n : UInt32)
    (rIdx parentStateIdx : Nat) (st : TRState) (tr : ExecTrace) :
    ((logMessageKeyAndStore me s dir seed pqSalt n rIdx parentStateIdx st).run tr).2.val =
      (tr.append (⟨TREvent.MessageKey s dir seed pqSalt n rIdx parentStateIdx⟩ : TREntry)).append (⟨⟨me, st⟩⟩ : StEntry) := by
  unfold logMessageKeyAndStore
  obtain ⟨hl1, hl2⟩ := logEvent_tr_run (TREvent.MessageKey s dir seed pqSalt n rIdx parentStateIdx) tr
  rw [run_bind_snd, hl1, hl2]; dsimp only
  simp only [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, Traceful.run_mk]

@[expose] def logSkippedKeysTr (s : SessionInfo) (pk : DY.Bytes) (rIdx sourceStateIdx : Nat) :
    DY.Bytes → UInt32 → Nat → ExecTrace → ExecTrace
  | _, _, 0, tr => tr
  | ck, n, k + 1, tr =>
    logSkippedKeysTr s pk rIdx sourceStateIdx (kdfCk ck).1 (n + 1) k
      (tr.append (⟨TREvent.SkippedKeyStored s pk n (kdfCk ck).2 rIdx sourceStateIdx⟩ : TREntry))

theorem logSkippedKeys_run (s : SessionInfo) (pk : DY.Bytes) (rIdx sourceStateIdx : Nat)
    (ck : DY.Bytes) (n : UInt32) (k : Nat) (tr : ExecTrace) :
    ((logSkippedKeys s pk rIdx sourceStateIdx ck n k).run tr).1 = some () ∧
      ((logSkippedKeys s pk rIdx sourceStateIdx ck n k).run tr).2.val =
        logSkippedKeysTr s pk rIdx sourceStateIdx ck n k tr := by
  induction k generalizing ck n tr with
  | zero => unfold logSkippedKeys logSkippedKeysTr; rw [Traceful.run_pure]; exact ⟨rfl, rfl⟩
  | succ k ih =>
    unfold logSkippedKeys logSkippedKeysTr; rw [run_bind_fst, run_bind_snd]
    obtain ⟨h1, h2⟩ := logEvent_tr_run (TREvent.SkippedKeyStored s pk n (kdfCk ck).2 rIdx sourceStateIdx) tr
    rw [h1, h2]; exact ih (kdfCk ck).1 (n + 1) _

theorem logSkippedKeysTr_length (s : SessionInfo) (pk : DY.Bytes) (rIdx sourceStateIdx : Nat)
    (ck : DY.Bytes) (n : UInt32) (k : Nat) (tr : ExecTrace) :
    (logSkippedKeysTr s pk rIdx sourceStateIdx ck n k tr).length = tr.length + k := by
  induction k generalizing ck n tr with
  | zero => exact (Nat.add_zero _).symm
  | succ k ih => unfold logSkippedKeysTr; rw [ih, length_append']; omega

theorem logSkippedKeysTr_le (s : SessionInfo) (pk : DY.Bytes) (rIdx sourceStateIdx : Nat)
    (ck : DY.Bytes) (n : UInt32) (k : Nat) (tr : ExecTrace) :
    tr ≤ logSkippedKeysTr s pk rIdx sourceStateIdx ck n k tr := by
  induction k generalizing ck n tr with
  | zero => exact Trace.le_refl tr
  | succ k ih => exact Trace.le_trans _ _ _ (Trace.append_le tr _) (ih (kdfCk ck).1 (n + 1) _)

private theorem at?_nonTr_logSkippedKeysTr {E : Type} [ExecTraceTypes.Has E]
    (hnone : ∀ ev : TREvent, (proj (DY.TraceEntryHas.inj (⟨ev⟩ : TREntry) : ExecTrace.Entry) : Option E) = none)
    (s : SessionInfo) (pk : DY.Bytes) (rIdx sourceStateIdx : Nat) (ck : DY.Bytes) (n : UInt32) (k : Nat)
    (tr : ExecTrace) (i : Nat) :
    ((logSkippedKeysTr s pk rIdx sourceStateIdx ck n k tr).at? i : Option E) = (tr.at? i : Option E) := by
  induction k generalizing ck n tr with
  | zero => rfl
  | succ k ih => unfold logSkippedKeysTr; rw [ih, at?_append_non_entry _ _ (hnone _)]

theorem at?_stEntry_logSkippedKeysTr (s : SessionInfo) (pk : DY.Bytes) (rIdx sourceStateIdx : Nat)
    (ck : DY.Bytes) (n : UInt32) (k : Nat) (tr : ExecTrace) (i : Nat) :
    ((logSkippedKeysTr s pk rIdx sourceStateIdx ck n k tr).at? i : Option StEntry) = (tr.at? i : Option StEntry) :=
  at?_nonTr_logSkippedKeysTr (fun _ => rfl) s pk rIdx sourceStateIdx ck n k tr i

theorem at?_random_logSkippedKeysTr (s : SessionInfo) (pk : DY.Bytes) (rIdx sourceStateIdx : Nat)
    (ck : DY.Bytes) (n : UInt32) (k : Nat) (tr : ExecTrace) (i : Nat) :
    ((logSkippedKeysTr s pk rIdx sourceStateIdx ck n k tr).at? i : Option DY.Random.ExecEntryT) =
      (tr.at? i : Option DY.Random.ExecEntryT) :=
  at?_nonTr_logSkippedKeysTr (fun _ => rfl) s pk rIdx sourceStateIdx ck n k tr i

theorem at?_pqEntry_logSkippedKeysTr (s : SessionInfo) (pk : DY.Bytes) (rIdx sourceStateIdx : Nat)
    (ck : DY.Bytes) (n : UInt32) (k : Nat) (tr : ExecTrace) (i : Nat) :
    ((logSkippedKeysTr s pk rIdx sourceStateIdx ck n k tr).at? i : Option PQEntry) = (tr.at? i : Option PQEntry) :=
  at?_nonTr_logSkippedKeysTr (fun _ => rfl) s pk rIdx sourceStateIdx ck n k tr i

private theorem NoNewExp.logSkippedKeysTr {tr tr' : ExecTrace} (h : NoNewExp tr tr')
    (s : SessionInfo) (pk : DY.Bytes) (rIdx sourceStateIdx : Nat) (ck : DY.Bytes) (n : UInt32) (k : Nat) :
    NoNewExp tr (logSkippedKeysTr s pk rIdx sourceStateIdx ck n k tr') := by
  induction k generalizing ck n tr' with
  | zero => exact h
  | succ k ih => exact ih (h.append_tr _ id) (kdfCk ck).1 (n + 1)

theorem at?_trEntry_logSkippedKeysTr_lt (s : SessionInfo) (pk : DY.Bytes) (rIdx sourceStateIdx : Nat)
    (ck : DY.Bytes) (n : UInt32) (k : Nat) (tr : ExecTrace) {i : Nat} (hi : i < tr.length) :
    ((logSkippedKeysTr s pk rIdx sourceStateIdx ck n k tr).at? i : Option TREntry) = (tr.at? i : Option TREntry) := by
  have hle := logSkippedKeysTr_le s pk rIdx sourceStateIdx ck n k tr
  have hi' := Nat.lt_of_lt_of_le hi (Trace.length_le _ _ hle)
  simp only [Trace.at?, hi, hi', ↓reduceDIte, ← Trace.at_le _ _ i hi hle]

theorem at?_trEntry_logSkippedKeysTr_add (s : SessionInfo) (pk : DY.Bytes) (rIdx sourceStateIdx : Nat)
    (ck : DY.Bytes) (n : UInt32) (k : Nat) (tr : ExecTrace) {j : Nat} (hj : j < k) :
    ((logSkippedKeysTr s pk rIdx sourceStateIdx ck n k tr).at? (tr.length + j) : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored s pk (n + UInt32.ofNat j) (kdfCk (chainKeyAt ck j)).2 rIdx sourceStateIdx⟩ := by
  induction k generalizing ck n tr j with
  | zero => omega
  | succ k ih =>
    unfold logSkippedKeysTr
    cases j with
    | zero =>
      rw [Nat.add_zero, at?_trEntry_logSkippedKeysTr_lt _ _ _ _ _ _ _ _ (by rw [length_append']; omega),
        Trace.at?_append, show n + UInt32.ofNat 0 = n from UInt32.add_zero n]; rfl
    | succ j' =>
      rw [show tr.length + (j' + 1) = (tr.append (⟨TREvent.SkippedKeyStored s pk n (kdfCk ck).2 rIdx sourceStateIdx⟩ : TREntry)).length + j'
            by rw [length_append']; omega,
          ih (kdfCk ck).1 (n + 1) _ (by omega),
          show (n + 1) + UInt32.ofNat j' = n + UInt32.ofNat (j' + 1) from UInt32.eq_of_toBitVec_eq (by
            change n.toBitVec + 1#32 + BitVec.ofNat 32 j' = n.toBitVec + BitVec.ofNat 32 (j' + 1)
            rw [BitVec.ofNat_add]; ac_rfl)]; rfl

theorem at?_trEntry_logSkippedKeysTr_exists (s : SessionInfo) (pk : DY.Bytes) (rIdx sourceStateIdx : Nat)
    (ck : DY.Bytes) (n : UInt32) (k : Nat) (tr : ExecTrace) {i : Nat}
    (hlo : tr.length ≤ i) (hhi : i < tr.length + k) :
    ∃ n' seed', ((logSkippedKeysTr s pk rIdx sourceStateIdx ck n k tr).at? i : Option TREntry) =
        some ⟨TREvent.SkippedKeyStored s pk n' seed' rIdx sourceStateIdx⟩ := by
  rw [show i = tr.length + (i - tr.length) by omega]
  exact ⟨_, _, at?_trEntry_logSkippedKeysTr_add s pk rIdx sourceStateIdx ck n k tr (by omega)⟩

theorem receiveMessage_run {idx : Nat} {tr : ExecTrace} {t : DY.Bytes}
    (hat : (tr.at? idx : Option Network.ExecEntryT) = some ⟨t⟩) :
    ((DY.Network.receiveMessage idx).run tr).1 = some t ∧ ((DY.Network.receiveMessage idx).run tr).2.val = tr := by
  simp only [DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1, Traceful.run_bind, Traceful.run_mk, Traceful.run_pure, hat, and_self]

theorem receiveSignalMsg_run {msgIdx : Nat} {tr : ExecTrace} {t : DY.Bytes} {msg : TRSignalMsg}
    (hmsg : tr.getMessageSentAt msgIdx = some t) (hparse : parseTrSignalMsg t = some msg)
    (hver : msg.version = messageVersion) :
    ((receiveSignalMsg msgIdx).run tr).1 = some msg ∧ ((receiveSignalMsg msgIdx).run tr).2.val = tr := by
  have hms := (Trace.MessageSentAt_eq_getMessageSentAt t msgIdx tr).mpr hmsg
  rw [DY.Trace.MessageSentAt_eq_1] at hms
  obtain ⟨hrm1, hrm2⟩ := receiveMessage_run hms
  unfold receiveSignalMsg; rw [run_bind_fst, run_bind_snd, hrm1, hrm2]; dsimp only
  rw [hparse]; dsimp only
  simp only [_root_.guard, hver, ↓reduceIte, Traceful.run_bind, Traceful.run_pure, and_self]

theorem verifyMacAndDecrypt_run {st : TRState} {msg : TRSignalMsg} {pqSalt seed ptTerm : DY.Bytes} (tr : ExecTrace)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext = some ptTerm) :
    ((verifyMacAndDecrypt st msg pqSalt seed).run tr).1 = some ptTerm ∧
      ((verifyMacAndDecrypt st msg pqSalt seed).run tr).2.val = tr := by
  unfold verifyMacAndDecrypt
  simp only [_root_.guard, hmac_eq, ↓reduceIte, hdec, Traceful.run_bind, Traceful.run_pure]
  dsimp [liftM, monadLift, MonadLift.monadLift]; simp only [Traceful.run_mk, Traceful.run_pure, and_self]

/-- Pure trace of `Move.decryptSkipped` on `tr`. -/
@[expose] def decSkippedTr (tr : ExecTrace) (me : Participant) (stateIdx skIdx rIdx _srcIdx : Nat)
    (st : TRState) (pk seed key pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) : ExecTrace :=
  let tr2 := ((tr.append (⟨key⟩ : Network.ExecEntryT)).append
    (⟨TREvent.SkippedKeyUsed (st.sessionInfo me) skIdx⟩ : TREntry)).append
    (⟨TREvent.Received me st.peer pk n ptTerm⟩ : TREntry)
  (tr2.append (⟨TREvent.MessageKey (st.sessionInfo me) .receiver seed pqSalt n rIdx stateIdx⟩ : TREntry)).append
    (⟨⟨me, { st with spqr := spqr' }⟩⟩ : StEntry)

theorem decSkippedTr_length (tr : ExecTrace) (me : Participant) (stateIdx skIdx rIdx srcIdx : Nat)
    (st : TRState) (pk seed key pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) :
    (decSkippedTr tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n).length = tr.length + 5 := by
  unfold decSkippedTr; dsimp only; simp only [length_append']

theorem decryptSkipped_next_eq {me : Participant} {stateIdx msgIdx skIdx pqIdx rIdx srcIdx : Nat}
    {spqrMsgIdx : UInt32} {wrapped : Bool} {tr : ExecTrace} {st : TRState}
    {t seed key pqSalt ptTerm spqr' : DY.Bytes} {msg : TRSignalMsg}
    (hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hmsg : tr.getMessageSentAt msgIdx = some t) (hparse : parseTrSignalMsg t = some msg)
    (hver : msg.version = messageVersion) (hsk : (tr.at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo me) msg.ratchetKey msg.counter seed rIdx srcIdx⟩)
    (hunused : skippedKeyUsedB tr skIdx = false)
    (hspqr : Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hpqSalt : ((tr.append (⟨key⟩ : Network.ExecEntryT)).at? pqIdx : Option Network.ExecEntryT) = some ⟨pqSalt⟩)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext = some ptTerm)
    (hfind : (findRecvChain st.toDRState.recv msg.ratchetKey).isSome = true) :
    (Move.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped).next tr =
      decSkippedTr tr me stateIdx skIdx rIdx srcIdx st msg.ratchetKey seed key pqSalt ptTerm spqr' msg.counter := by
  obtain ⟨hrcv1, hrcv2⟩ := receiveSignalMsg_run hmsg hparse hver
  let tr_k := tr.append (⟨key⟩ : Network.ExecEntryT)
  obtain ⟨hsm1, hsm2⟩ := sendMessage_run key tr
  obtain ⟨hrm1, hrm2⟩ := receiveMessage_run hpqSalt
  obtain ⟨hv1, hv2⟩ := verifyMacAndDecrypt_run tr_k hmac_eq hdec
  obtain ⟨hu1, hu2⟩ := logEvent_tr_run (TREvent.SkippedKeyUsed (st.sessionInfo me) skIdx) tr_k
  obtain ⟨hr1, hr2⟩ := logEvent_tr_run (TREvent.Received me st.peer msg.ratchetKey msg.counter ptTerm)
    (tr_k.append (⟨TREvent.SkippedKeyUsed (st.sessionInfo me) skIdx⟩ : TREntry))
  unfold Move.next Move.act; rw [run_bind_pure_val]; unfold messageDecryptSkipped
  rw [run_bind_snd, hst, getLocalState_snd]; dsimp only
  rw [run_bind_snd, hrcv1, hrcv2]; dsimp only
  rw [run_bind_snd, show ((DY.getEntry skIdx : Traceful TREntry).run tr).1 =
        some ⟨TREvent.SkippedKeyStored (st.sessionInfo me) msg.ratchetKey msg.counter seed rIdx srcIdx⟩
      by simp [DY.getEntry_eq_1, Traceful.run_mk, hsk],
    show ((DY.getEntry skIdx : Traceful TREntry).run tr).2.val = tr by simp [DY.getEntry_eq_1, Traceful.run_mk]]; dsimp only
  simp only [_root_.guard, hfind, true_and, ↓reduceIte]; rw [run_bind_snd, Traceful.run_pure]; dsimp only
  rw [run_bind_snd, show ((guardTrace fun tr => !skippedKeyUsedB tr skIdx).run tr).1 = some () by simp [guardTrace, Traceful.run_mk, hunused],
    show ((guardTrace fun tr => !skippedKeyUsedB tr skIdx).run tr).2.val = tr by simp [guardTrace, Traceful.run_mk]]; dsimp only
  rw [hspqr]; dsimp only
  rw [run_bind_snd, hsm1, hsm2]; dsimp only; rw [run_bind_snd, hrm1, hrm2]; dsimp only
  rw [run_bind_snd, hv1, hv2]; dsimp only; rw [run_bind_snd, hu1, hu2]; dsimp only
  rw [run_bind_snd, hr1, hr2]; dsimp only; exact logMessageKeyAndStore_run_snd ..

theorem at?_random_decSkippedTr (tr : ExecTrace) (me : Participant) (stateIdx skIdx rIdx srcIdx : Nat) (st : TRState)
    (pk seed key pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) (i : Nat) :
    ((decSkippedTr tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n).at? i :
      Option DY.Random.ExecEntryT) = (tr.at? i : Option DY.Random.ExecEntryT) := by
  unfold decSkippedTr; dsimp only
  rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
      at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl]

private theorem newRandoms_eq_nil_of_at?_eq (tr tr' : ExecTrace)
    (h : ∀ i, tr.length ≤ i → (tr'.at? i : Option DY.Random.ExecEntryT) = (tr.at? i : Option DY.Random.ExecEntryT)) :
    newRandoms tr tr' = [] :=
  List.filterMap_eq_nil_iff.mpr fun i hi => by
    have hlo := (mem_newIndices.mp hi).1; rw [h i hlo, at?_ge_length tr hlo]; rfl

theorem newRandoms_decSkippedTr (tr : ExecTrace) (me : Participant) (stateIdx skIdx rIdx srcIdx : Nat) (st : TRState)
    (pk seed key pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) :
    newRandoms tr (decSkippedTr tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n) = [] :=
  newRandoms_eq_nil_of_at?_eq tr _ fun _ _ => at?_random_decSkippedTr ..

private theorem receivedPlaintext_append_nonRecv {tr0 tr : ExecTrace} (hle : tr0.length ≤ tr.length)
    (ev : TREvent) (h : match ev with | .Received .. => False | _ => True) :
    receivedPlaintext tr0 (tr.append (⟨ev⟩ : TREntry)) = receivedPlaintext tr0 tr := by
  rw [receivedPlaintext_append hle]
  have hr : receivedAt (tr.append (⟨ev⟩ : TREntry)) tr.length = none := by
    simp only [receivedAt, DY.Trace.getEventAt_eq_1, at?_append_self']
    cases ev <;> first | exact False.elim h | rfl
  rw [hr, Option.or_none]

theorem receivedPlaintext_decSkippedTr (tr : ExecTrace) (me : Participant)
    (stateIdx skIdx rIdx srcIdx : Nat) (st : TRState) (pk seed key pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) :
    receivedPlaintext tr (decSkippedTr tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n) =
      some ptTerm := by
  unfold decSkippedTr; dsimp only
  rw [receivedPlaintext_append_of_proj (by simp only [length_append']; omega) _ rfl,
    receivedPlaintext_append_nonRecv (by simp only [length_append']; omega) _ trivial,
    receivedPlaintext_append (by simp only [length_append']; omega),
    receivedPlaintext_append_nonRecv (by simp only [length_append']; omega) _ trivial,
    receivedPlaintext_append_of_proj (Nat.le_refl _) _ rfl, receivedPlaintext_self]
  simp only [receivedAt, DY.Trace.getEventAt_eq_1, at?_append_self', Option.none_or]

theorem exposures_decSkippedTr (tr : ExecTrace) (me : Participant) (stateIdx skIdx rIdx srcIdx : Nat) (st : TRState)
    (pk seed key pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) :
    exposures tr (decSkippedTr tr me stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n) = [] :=
  ((((((NoNewExp.refl tr).append_nonTr _ rfl rfl).append_tr _ id).append_tr _ id).append_tr _ id).append_nonTr _ rfl rfl).exposures_eq_nil

/-- Shared tail trace of `TripleRatchet.messageDecrypt` after `tr_pre`. -/
@[expose] def decTailTr (tr_pre : ExecTrace) (me : Participant) (stateIdx : Nat)
    (st1 : TRState) (c c' : RecvChain) (pk seed pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) : ExecTrace :=
  let tr_sk := logSkippedKeysTr (st1.sessionInfo me) pk c.rIdx stateIdx c.chainKey c.index
    (n.toNat - c.index.toNat) tr_pre
  let tr_rcv := tr_sk.append (⟨TREvent.Received me st1.peer pk n ptTerm⟩ : TREntry)
  (tr_rcv.append (⟨TREvent.MessageKey (st1.sessionInfo me) .receiver seed pqSalt n c.rIdx stateIdx⟩ : TREntry)).append
    (⟨⟨me, { st1 with recv := setRecvChain st1.recv c', spqr := spqr' }⟩⟩ : StEntry)

theorem decTailTr_length (tr_pre : ExecTrace) (me : Participant) (stateIdx : Nat)
    (st1 : TRState) (c c' : RecvChain) (pk seed pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) :
    (decTailTr tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n).length =
      tr_pre.length + (n.toNat - c.index.toNat) + 3 := by
  unfold decTailTr; dsimp only; simp only [length_append', logSkippedKeysTr_length]

theorem at?_random_decTailTr (tr_pre : ExecTrace) (me : Participant) (stateIdx : Nat)
    (st1 : TRState) (c c' : RecvChain) (pk seed pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) (i : Nat) :
    ((decTailTr tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n).at? i :
      Option DY.Random.ExecEntryT) = (tr_pre.at? i : Option DY.Random.ExecEntryT) := by
  unfold decTailTr; dsimp only
  rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
      at?_append_non_entry _ _ rfl, at?_random_logSkippedKeysTr]

theorem at?_pqEntry_decTailTr (tr_pre : ExecTrace) (me : Participant) (stateIdx : Nat)
    (st1 : TRState) (c c' : RecvChain) (pk seed pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) (i : Nat) :
    ((decTailTr tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n).at? i :
      Option PQEntry) = (tr_pre.at? i : Option PQEntry) := by
  unfold decTailTr; dsimp only
  rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
      at?_append_non_entry _ _ rfl, at?_pqEntry_logSkippedKeysTr]

theorem at?_trEntry_decTailTr_lt (tr_pre : ExecTrace) (me : Participant) (stateIdx : Nat)
    (st1 : TRState) (c c' : RecvChain) (pk seed pqSalt ptTerm spqr' : DY.Bytes)
    (n : UInt32) {i : Nat} (hi : i < tr_pre.length) :
    ((decTailTr tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n).at? i : Option TREntry) =
      (tr_pre.at? i : Option TREntry) := by
  unfold decTailTr; dsimp only
  rw [at?_append_non_entry _ _ rfl,
      at?_append_lt _ _ (by simp only [length_append', logSkippedKeysTr_length]; omega),
      at?_append_lt _ _ (by simp only [logSkippedKeysTr_length]; omega),
      at?_trEntry_logSkippedKeysTr_lt _ _ _ _ _ _ _ _ hi]

private theorem NoNewExp.decTailTr {tr tr_pre : ExecTrace} (h : NoNewExp tr tr_pre)
    (me : Participant) (stateIdx : Nat) (st1 : TRState) (c c' : RecvChain)
    (pk seed pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) :
    NoNewExp tr (decTailTr tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n) :=
  ((((h.logSkippedKeysTr ..).append_tr _ id).append_tr _ id).append_nonTr _ rfl rfl)

private theorem receivedPlaintext_logSkippedKeysTr {tr0 tr : ExecTrace} (hle : tr0.length ≤ tr.length)
    (s : SessionInfo) (pk : DY.Bytes) (rIdx sourceStateIdx : Nat) (ck : DY.Bytes) (n : UInt32) (k : Nat) :
    receivedPlaintext tr0 (logSkippedKeysTr s pk rIdx sourceStateIdx ck n k tr) = receivedPlaintext tr0 tr := by
  induction k generalizing ck n tr with
  | zero => rfl
  | succ k ih =>
    unfold logSkippedKeysTr
    rw [ih (by rw [length_append']; omega), receivedPlaintext_append_nonRecv hle _ trivial]

theorem receivedPlaintext_decTailTr {tr0 tr_pre : ExecTrace} (hle : tr0.length ≤ tr_pre.length)
    (hpre : receivedPlaintext tr0 tr_pre = none)
    (me : Participant) (stateIdx : Nat) (st1 : TRState) (c c' : RecvChain)
    (pk seed pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) :
    receivedPlaintext tr0 (decTailTr tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n) = some ptTerm := by
  unfold decTailTr; dsimp only
  rw [receivedPlaintext_append_of_proj (by simp only [length_append', logSkippedKeysTr_length]; omega) _ rfl,
    receivedPlaintext_append_nonRecv (by simp only [length_append', logSkippedKeysTr_length]; omega) _ trivial,
    receivedPlaintext_append (by simp only [logSkippedKeysTr_length]; omega),
    receivedPlaintext_logSkippedKeysTr hle, hpre]
  simp only [receivedAt, DY.Trace.getEventAt_eq_1, at?_append_self', Option.none_or]

theorem ensureReceiverChain_run_noRatchet {st : TRState} {pk : DY.Bytes} {c : RecvChain}
    (tr : ExecTrace) (hfind : findRecvChain st.recv pk = some c) :
    ((ensureReceiverChain st pk).run tr).1 = some (st, c, false) ∧
      ((ensureReceiverChain st pk).run tr).2.val = tr := by
  sym_zeta_simp [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
  unfold recvChainFor TRState.toDRState; dsimp only; rw [hfind]; dsimp only
  rw [Traceful.run_pure]; exact ⟨rfl, rfl⟩

/-- Pure state/chain output of `TripleRatchet.dhRatchetStep st theirPk` at trace length `rngIdx`. -/
@[expose] def trDhRatchetState (st : TRState) (theirPk : DY.Bytes) (rngIdx : Nat) : TRState × RecvChain :=
  let (rk1, ckr) := createChain st.rk theirPk st.dhs
  let dhs := randTerm rngIdx 32
  let (rk2, cks) := createChain rk1 theirPk dhs
  let c : RecvChain := { ratchetKey := theirPk, chainKey := ckr, index := 0, rIdx := st.rIdx + 2 }
  let recv := (st.recv ++ [c]).drop ((st.recv.length + 1) - maxReceiverChains)
  let pn := if st.ns = 0 then 0 else st.ns - 1
  ({ st with rk := rk2, dhs, cks, ns := 0, pn, rIdx := st.rIdx + 2, recv }, c)

theorem ensureReceiverChain_run_ratchet {st : TRState} {pk : DY.Bytes}
    (tr : ExecTrace) (hfind : findRecvChain st.recv pk = none) (hlow : x25519LowOrder pk = false) :
    ((ensureReceiverChain st pk).run tr).1 =
      some ((trDhRatchetState st pk tr.length).1, (trDhRatchetState st pk tr.length).2, true) ∧
      ((ensureReceiverChain st pk).run tr).2.val = tr.append (⟨32⟩ : DY.Random.ExecEntryT) := by
  sym_zeta_simp [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
  unfold recvChainFor TRState.toDRState; dsimp only; rw [hfind]
  simp only [hlow, Bool.false_eq_true, ↓reduceIte]
  sym_zeta_simp [DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]; unfold trDhRatchetState
  simp only [_root_.guard, hlow, Bool.not_false, ↓reduceIte, DY.Random.genRand_eq_1, DY.appendEntry_eq_1,
    Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]; exact ⟨rfl, trivial⟩

theorem decrypt_next_noRatchet_eq {me : Participant} {stateIdx msgIdx pqIdx : Nat}
    {spqrMsgIdx : UInt32} {wrapped : Bool} {tr : ExecTrace} {st : TRState}
    {t seed key pqSalt ptTerm spqr' : DY.Bytes} {msg : TRSignalMsg} {c c' : RecvChain}
    (hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hmsg : tr.getMessageSentAt msgIdx = some t) (hparse : parseTrSignalMsg t = some msg)
    (hver : msg.version = messageVersion) (hfind : findRecvChain st.recv msg.ratchetKey = some c)
    (hcons : consumeMessageKey c msg.counter = some (seed, c'))
    (hspqr : Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hpqSalt : ((tr.append (⟨key⟩ : Network.ExecEntryT)).at? pqIdx : Option Network.ExecEntryT) = some ⟨pqSalt⟩)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext = some ptTerm) :
    (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr =
      decTailTr (tr.append (⟨key⟩ : Network.ExecEntryT)) me stateIdx st c c'
        msg.ratchetKey seed pqSalt ptTerm spqr' msg.counter := by
  obtain ⟨hrcv1, hrcv2⟩ := receiveSignalMsg_run hmsg hparse hver
  obtain ⟨hens1, hens2⟩ := ensureReceiverChain_run_noRatchet tr hfind
  let tr_k := tr.append (⟨key⟩ : Network.ExecEntryT)
  obtain ⟨hsm1, hsm2⟩ := sendMessage_run key tr
  obtain ⟨hrm1, hrm2⟩ := receiveMessage_run hpqSalt
  obtain ⟨hv1, hv2⟩ := verifyMacAndDecrypt_run tr_k hmac_eq hdec
  obtain ⟨hsk1, hsk2⟩ := logSkippedKeys_run (st.sessionInfo me) msg.ratchetKey c.rIdx stateIdx
    c.chainKey c.index (msg.counter.toNat - c.index.toNat) tr_k
  obtain ⟨hr1, hr2⟩ := logEvent_tr_run (TREvent.Received me st.peer msg.ratchetKey msg.counter ptTerm)
    (logSkippedKeysTr (st.sessionInfo me) msg.ratchetKey c.rIdx stateIdx c.chainKey c.index
      (msg.counter.toNat - c.index.toNat) tr_k)
  unfold Move.next Move.act; rw [run_bind_pure_val]; sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
  rw [run_bind_snd, hst, getLocalState_snd]; dsimp only
  rw [run_bind_snd, hrcv1, hrcv2]; dsimp only; rw [run_bind_snd, hens1, hens2]; dsimp only
  rw [hcons]; dsimp only; rw [hspqr]; dsimp only; rw [run_bind_snd, hsm1, hsm2]; dsimp only
  rw [run_bind_snd, hrm1, hrm2]; dsimp only; rw [run_bind_snd, hv1, hv2]; dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [run_bind_snd, hsk1, hsk2]; dsimp only; rw [run_bind_snd, hr1, hr2]; dsimp only
  exact logMessageKeyAndStore_run_snd ..

theorem newRandoms_decNoRatchet (tr : ExecTrace) (me : Participant) (stateIdx : Nat)
    (st : TRState) (c c' : RecvChain) (pk seed key pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) :
    newRandoms tr (decTailTr (tr.append (⟨key⟩ : Network.ExecEntryT)) me stateIdx st c c'
      pk seed pqSalt ptTerm spqr' n) = [] :=
  newRandoms_eq_nil_of_at?_eq tr _ fun _ _ => by rw [at?_random_decTailTr, at?_append_non_entry _ _ rfl]

theorem exposures_decNoRatchet (tr : ExecTrace) (me : Participant) (stateIdx : Nat)
    (st : TRState) (c c' : RecvChain) (pk seed key pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) :
    exposures tr (decTailTr (tr.append (⟨key⟩ : Network.ExecEntryT)) me stateIdx st c c'
      pk seed pqSalt ptTerm spqr' n) = [] :=
  (((NoNewExp.refl tr).append_nonTr _ rfl rfl).decTailTr ..).exposures_eq_nil

/-- Prefix trace of `TripleRatchet.messageDecrypt` in the DH-ratchet case. -/
@[expose] def decRatchetPreTr (tr : ExecTrace) (me : Participant) (st1 : TRState) (pk key : DY.Bytes) : ExecTrace :=
  (((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨key⟩ : Network.ExecEntryT)).append
    (⟨TREvent.DHRatchet me st1.peer pk (DY.DiffieHellman.dhPk st1.dhs)⟩ : TREntry)).append
    (⟨TREvent.HonestDH (st1.sessionInfo me) st1.dhs (st1.rIdx - 2)⟩ : TREntry)

theorem decRatchetPreTr_length (tr : ExecTrace) (me : Participant) (st1 : TRState)
    (pk key : DY.Bytes) : (decRatchetPreTr tr me st1 pk key).length = tr.length + 4 := by
  unfold decRatchetPreTr; simp only [length_append']

theorem decrypt_next_ratchet_eq {me : Participant} {stateIdx msgIdx pqIdx : Nat}
    {spqrMsgIdx : UInt32} {wrapped : Bool} {tr : ExecTrace} {st : TRState}
    {t seed key pqSalt ptTerm spqr' : DY.Bytes} {msg : TRSignalMsg} {c' : RecvChain}
    (hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hmsg : tr.getMessageSentAt msgIdx = some t) (hparse : parseTrSignalMsg t = some msg)
    (hver : msg.version = messageVersion) (hfind : findRecvChain st.recv msg.ratchetKey = none)
    (hlow : x25519LowOrder msg.ratchetKey = false)
    (hcons : consumeMessageKey (trDhRatchetState st msg.ratchetKey tr.length).2 msg.counter = some (seed, c'))
    (hspqr : Spqr.spqrRecv (trDhRatchetState st msg.ratchetKey tr.length).1.spqr
      msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hpqSalt : (((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append
      (⟨key⟩ : Network.ExecEntryT)).at? pqIdx : Option Network.ExecEntryT) = some ⟨pqSalt⟩)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
      (trDhRatchetState st msg.ratchetKey tr.length).1.peerIk
      (trDhRatchetState st msg.ratchetKey tr.length).1.myIk msg.wire)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext = some ptTerm) :
    let st1 := (trDhRatchetState st msg.ratchetKey tr.length).1
    let c := (trDhRatchetState st msg.ratchetKey tr.length).2
    (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr =
      decTailTr (decRatchetPreTr tr me st1 msg.ratchetKey key) me stateIdx st1 c c'
        msg.ratchetKey seed pqSalt ptTerm spqr' msg.counter := by
  dsimp only
  let st1 := (trDhRatchetState st msg.ratchetKey tr.length).1
  let c := (trDhRatchetState st msg.ratchetKey tr.length).2
  obtain ⟨hrcv1, hrcv2⟩ := receiveSignalMsg_run hmsg hparse hver
  obtain ⟨hens1, hens2⟩ := ensureReceiverChain_run_ratchet tr hfind hlow
  let tr_r := tr.append (⟨32⟩ : DY.Random.ExecEntryT)
  let tr_k := tr_r.append (⟨key⟩ : Network.ExecEntryT)
  obtain ⟨hsm1, hsm2⟩ := sendMessage_run key tr_r
  obtain ⟨hrm1, hrm2⟩ := receiveMessage_run hpqSalt
  obtain ⟨hv1, hv2⟩ := verifyMacAndDecrypt_run tr_k hmac_eq hdec
  obtain ⟨hdh1, hdh2⟩ := logEvent_tr_run
    (TREvent.DHRatchet me st1.peer msg.ratchetKey (DY.DiffieHellman.dhPk st1.dhs)) tr_k
  obtain ⟨hhd1, hhd2⟩ := logEvent_tr_run (TREvent.HonestDH (st1.sessionInfo me) st1.dhs (st1.rIdx - 2))
    (tr_k.append (⟨TREvent.DHRatchet me st1.peer msg.ratchetKey (DY.DiffieHellman.dhPk st1.dhs)⟩ : TREntry))
  obtain ⟨hsk1, hsk2⟩ := logSkippedKeys_run (st1.sessionInfo me) msg.ratchetKey c.rIdx stateIdx
    c.chainKey c.index (msg.counter.toNat - c.index.toNat) (decRatchetPreTr tr me st1 msg.ratchetKey key)
  obtain ⟨hr1, hr2⟩ := logEvent_tr_run (TREvent.Received me st1.peer msg.ratchetKey msg.counter ptTerm)
    (logSkippedKeysTr (st1.sessionInfo me) msg.ratchetKey c.rIdx stateIdx c.chainKey c.index
      (msg.counter.toNat - c.index.toNat) (decRatchetPreTr tr me st1 msg.ratchetKey key))
  unfold Move.next Move.act; rw [run_bind_pure_val]; sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
  rw [run_bind_snd, hst, getLocalState_snd]; dsimp only
  rw [run_bind_snd, hrcv1, hrcv2]; dsimp only; rw [run_bind_snd, hens1, hens2]; dsimp only
  rw [hcons]; dsimp only; rw [hspqr]; dsimp only; rw [run_bind_snd, hsm1, hsm2]; dsimp only
  rw [run_bind_snd, hrm1, hrm2]; dsimp only; rw [run_bind_snd, hv1, hv2]; dsimp only; simp only [↓reduceIte]
  dsimp only [st1, c, decRatchetPreTr, tr_k, tr_r] at hdh1 hdh2 hhd1 hhd2 hsk1 hsk2 hr1 hr2 ⊢
  rw [run_bind_snd, hdh1, hdh2]; dsimp only; rw [run_bind_snd, hhd1, hhd2]; dsimp only
  rw [run_bind_snd, hsk1, hsk2]; dsimp only; rw [run_bind_snd, hr1, hr2]; dsimp only
  exact logMessageKeyAndStore_run_snd ..

theorem newRandoms_decRatchet (tr : ExecTrace) (me : Participant) (stateIdx : Nat)
    (st1 : TRState) (c c' : RecvChain) (pk seed key pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) :
    newRandoms tr (decTailTr (decRatchetPreTr tr me st1 pk key) me stateIdx st1 c c'
      pk seed pqSalt ptTerm spqr' n) = [(randTerm tr.length 32, 32)] := by
  let tr' := decTailTr (decRatchetPreTr tr me st1 pk key) me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n
  have hlen : tr'.length - tr.length = 1 + (3 + ((n.toNat - c.index.toNat) + 3)) := by
    dsimp only [tr']; rw [decTailTr_length, decRatchetPreTr_length]; omega
  unfold newRandoms newIndices
  rw [hlen, ← List.range'_append (s := tr.length) (m := 1) (n := 3 + ((n.toNat - c.index.toNat) + 3)) (step := 1),
      Nat.one_mul, List.filterMap_append]
  have h0 : (tr'.at? tr.length : Option DY.Random.ExecEntryT) = some ⟨32⟩ := by
    dsimp only [tr']; rw [at?_random_decTailTr]; unfold decRatchetPreTr
    rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl, Trace.at?_append]
  have hrest : (List.range' (tr.length + 1) (3 + ((n.toNat - c.index.toNat) + 3))).filterMap
      (fun i => (tr'.at? i : Option DY.Random.ExecEntryT).map fun r => (randTerm i r.length, r.length)) = [] :=
    List.filterMap_eq_nil_iff.mpr fun i hi => by
      rw [List.mem_range'_1] at hi; dsimp only [tr']; rw [at?_random_decTailTr]; unfold decRatchetPreTr
      rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
          at?_ge_length (tr.append (⟨32⟩ : DY.Random.ExecEntryT)) (by rw [length_append']; omega)]; rfl
  rw [hrest, List.append_nil]
  dsimp only [tr'] at h0
  simp only [List.range'_succ, List.range'_zero, List.filterMap_cons, List.filterMap_nil, h0, Option.map_some]

theorem receivedPlaintext_decRatchetPreTr (tr : ExecTrace) (me : Participant) (st1 : TRState) (pk key : DY.Bytes) :
    receivedPlaintext tr (decRatchetPreTr tr me st1 pk key) = none := by
  unfold decRatchetPreTr
  rw [receivedPlaintext_append_nonRecv (by simp only [length_append']; omega) _ trivial,
    receivedPlaintext_append_nonRecv (by simp only [length_append']; omega) _ trivial,
    receivedPlaintext_append_of_proj (by simp only [length_append']; omega) _ rfl,
    receivedPlaintext_append_of_proj (Nat.le_refl _) _ rfl, receivedPlaintext_self]

theorem exposures_decRatchet (tr : ExecTrace) (me : Participant) (stateIdx : Nat)
    (st1 : TRState) (c c' : RecvChain) (pk seed key pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) :
    exposures tr (decTailTr (decRatchetPreTr tr me st1 pk key) me stateIdx st1 c c'
      pk seed pqSalt ptTerm spqr' n) = [] :=
  ((((((NoNewExp.refl tr).append_nonTr _ rfl rfl).append_nonTr _ rfl rfl).append_tr _ id).append_tr _ id).decTailTr ..).exposures_eq_nil

/-! ## `MatchedPrefix`, Snapshot, and `TRNsBound` Step Lemmas -/

private theorem matchedPrefix_step_whisper {interpretation : ExternInterpretation} {r₀ : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms₁ : List Move} {m : Move}
    {τ rest : List MachineEvent} {vrest : List VisEntry} {me : Participant}
    {t : DY.Bytes} {body : HwBytes} (hmp : MatchedPrefix interpretation r₀ S who g ms₁ τ)
    (hrun' : ModelRun r₀ (ms₁ ++ [m])) (hparty : m.party? = some me) (hpath : m.prekeyPath? = none)
    (hwho : who[callCount (runVis r₀ ms₁)]? = some me)
    (ht_rep : t ∈ recvRepresentations interpretation r₀ S g ms₁ body)
    (hvis : m.vis (runTraceMoves r₀ ms₁) = trEntry .recv t :: vrest)
    (hcs_rest : callStarts rest = []) (hnorecv : ∀ v ∈ vrest, v.kind ≠ .recv)
    (hfor_rest : List.Forall₂ (EventMatchesEntry interpretation r₀ S g) rest vrest) :
    MatchedPrefix interpretation r₀ S who g (ms₁ ++ [m]) (τ ++ (.recv (wireWhisperTag :: body) :: rest)) := by
  have hrole := Stage1Wire.roleFaithful_snoc hmp.2.2.1
    (fun p hp => by rw [hparty, Option.some.injEq] at hp; subst hp; exact hwho)
  have hp1 := Stage1Wire.pathFaithful_snoc_of_prekeyPath_none hmp.2.2.2.1 hpath
  have hpf' : PathFaithful interpretation r₀ S g (ms₁ ++ [m]) (τ ++ (.recv (wireWhisperTag :: body) :: rest)) := by
    intro i m' promote b pf hi hpr hcs hp
    rw [show callStarts (τ ++ (.recv (wireWhisperTag :: body) :: rest)) = callStarts τ ++ [.recv (wireWhisperTag :: body)] by
      unfold callStarts at hcs_rest ⊢; rw [List.filter_append, List.filter_cons, hcs_rest]; rfl] at hcs
    by_cases hk : callCount (runVis r₀ ((ms₁ ++ [m]).take i)) < (callStarts τ).length
    · rw [List.getElem?_append_left hk] at hcs; exact hp1 i m' promote b pf hi hpr hcs hp
    · have hk_lt := (List.getElem?_eq_some_iff.mp hcs).1
      simp only [List.length_append, List.length_singleton] at hk_lt
      rw [show callCount (runVis r₀ ((ms₁ ++ [m]).take i)) = (callStarts τ).length by omega,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq, MachineEvent.recv.injEq] at hcs; subst hcs; cases hp
  have hrf' : ReadFaithful interpretation r₀ S g (ms₁ ++ [m]) (τ ++ (.recv (wireWhisperTag :: body) :: rest)) := by
    intro ev hev hkind
    have hlen : ∀ {l₁ : List MachineEvent} {l₂ : List VisEntry},
        List.Forall₂ (EventMatchesEntry interpretation r₀ S g) l₁ l₂ → l₁.length = l₂.length :=
      fun h => by induction h <;> simp [*]
    rw [runVis_snoc, hvis, List.zip_append (hlen hmp.2.2.2.2.2)] at hev
    rcases List.mem_append.mp hev with hold | hnew
    · have ho := hmp.2.2.2.2.1 ev hold hkind
      split at ho
      · exact Stage1Wire.recvRepresentations_mono_append ho
      · exact fun p hp => Stage1Wire.recvRepresentations_mono_append (ho p hp)
      · exact Stage1Wire.preKeyRepresentations_mono_append ho
      · exact trivial
    · rcases List.mem_cons.mp hnew with rfl | htail
      · exact Stage1Wire.recvRepresentations_mono_append ht_rep
      · exact absurd hkind (hnorecv ev.2 (List.of_mem_zip htail).2)
  exact matchedPrefix_snoc hmp hrun' hrole hpf' hrf'
    (hvis ▸ .cons ⟨rfl, t, rfl, by rw [eventBytes, ht_rep.2.1]⟩ hfor_rest)

theorem matchedPrefix_step_decryptSkipped {interpretation : ExternInterpretation} {r₀ : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms₁ : List Move} {τ : List MachineEvent}
    {me : Participant} {stateIdx msgIdx skIdx pqIdx rIdx srcIdx : Nat}
    {spqrMsgIdx : UInt32} {st : TRState}
    {t seed key pqSalt ptTerm spqr' : DY.Bytes} {msg : TRSignalMsg} {body outPt : HwBytes}
    (hmp : MatchedPrefix interpretation r₀ S who g ms₁ τ)
    (hcur : isCurrentSnapshot (runTraceMoves r₀ ms₁) stateIdx = true)
    (hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms₁)).1 = some st)
    (hmsg : (runTraceMoves r₀ ms₁).getMessageSentAt msgIdx = some t)
    (hparse : parseTrSignalMsg t = some msg) (hver : msg.version = messageVersion)
    (hsk : ((runTraceMoves r₀ ms₁).at? skIdx : Option TREntry) =
      some ⟨TREvent.SkippedKeyStored (st.sessionInfo me) msg.ratchetKey msg.counter seed rIdx srcIdx⟩)
    (hunused : skippedKeyUsedB (runTraceMoves r₀ ms₁) skIdx = false)
    (hspqr : Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hpqSalt : (((runTraceMoves r₀ ms₁).append (⟨key⟩ : Network.ExecEntryT)).at? pqIdx :
      Option Network.ExecEntryT) = some ⟨pqSalt⟩)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext = some ptTerm)
    (_ht_gam : gamma interpretation S g t = body) (hpt_gam : gamma interpretation S g ptTerm = outPt)
    (hwho : who[callCount (runVis r₀ ms₁)]? = some me)
    (ht_rep : t ∈ recvRepresentations interpretation r₀ S g ms₁ body)
    (hfind : (findRecvChain st.toDRState.recv msg.ratchetKey).isSome = true) :
    MatchedPrefix interpretation r₀ S who g (ms₁ ++ [.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx false])
      (τ ++ [.recv (wireWhisperTag :: body), .accept outPt]) :=
  matchedPrefix_step_whisper hmp
    (modelRun_snoc_decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx false hmp.2.1 hcur)
    rfl rfl hwho ht_rep
    (by rw [vis_decryptSkipped_false (decryptSkipped_next_eq (wrapped := false) hst hmsg hparse hver hsk hunused hspqr hpqSalt hmac_eq hdec hfind),
          hmsg, newRandoms_decSkippedTr, receivedPlaintext_decSkippedTr, exposures_decSkippedTr]; rfl)
    rfl (by simp [trEntry]) (.cons ⟨rfl, by simp [trEntry, eventBytes, hpt_gam]⟩ .nil)

theorem matchedPrefix_step_decrypt_noRatchet {interpretation : ExternInterpretation} {r₀ : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms₁ : List Move} {τ : List MachineEvent}
    {me : Participant} {stateIdx msgIdx pqIdx : Nat}
    {spqrMsgIdx : UInt32} {st : TRState} {c c' : RecvChain}
    {t seed key pqSalt ptTerm spqr' : DY.Bytes} {msg : TRSignalMsg} {body outPt : HwBytes}
    (hmp : MatchedPrefix interpretation r₀ S who g ms₁ τ)
    (hcur : isCurrentSnapshot (runTraceMoves r₀ ms₁) stateIdx = true)
    (hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms₁)).1 = some st)
    (hmsg : (runTraceMoves r₀ ms₁).getMessageSentAt msgIdx = some t)
    (hparse : parseTrSignalMsg t = some msg) (hver : msg.version = messageVersion)
    (hfind : findRecvChain st.recv msg.ratchetKey = some c)
    (hcons : consumeMessageKey c msg.counter = some (seed, c'))
    (hspqr : Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hpqSalt : (((runTraceMoves r₀ ms₁).append (⟨key⟩ : Network.ExecEntryT)).at? pqIdx :
      Option Network.ExecEntryT) = some ⟨pqSalt⟩)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext = some ptTerm)
    (_ht_gam : gamma interpretation S g t = body) (hpt_gam : gamma interpretation S g ptTerm = outPt)
    (hwho : who[callCount (runVis r₀ ms₁)]? = some me)
    (ht_rep : t ∈ recvRepresentations interpretation r₀ S g ms₁ body) :
    MatchedPrefix interpretation r₀ S who g (ms₁ ++ [.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx false])
      (τ ++ [.recv (wireWhisperTag :: body), .accept outPt]) :=
  matchedPrefix_step_whisper hmp (modelRun_snoc_decrypt me stateIdx msgIdx pqIdx spqrMsgIdx false hmp.2.1 hcur)
    rfl rfl hwho ht_rep
    (by rw [vis_decrypt_false (decrypt_next_noRatchet_eq (wrapped := false) hst hmsg hparse hver hfind hcons hspqr hpqSalt hmac_eq hdec),
          hmsg, newRandoms_decNoRatchet,
          receivedPlaintext_decTailTr (by rw [length_append']; omega)
            (by rw [receivedPlaintext_append_of_proj (Nat.le_refl _) _ rfl, receivedPlaintext_self]),
          exposures_decNoRatchet]; rfl)
    rfl (by simp [trEntry]) (.cons ⟨rfl, by simp [trEntry, eventBytes, hpt_gam]⟩ .nil)

theorem matchedPrefix_step_decrypt_ratchet {interpretation : ExternInterpretation} {r₀ : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms₁ : List Move} {τ : List MachineEvent}
    {me : Participant} {stateIdx msgIdx pqIdx : Nat}
    {spqrMsgIdx : UInt32} {st : TRState} {c' : RecvChain}
    {t seed key pqSalt ptTerm spqr' : DY.Bytes} {msg : TRSignalMsg} {body rngBytes outPt : HwBytes}
    (hmp : MatchedPrefix interpretation r₀ S who g ms₁ τ)
    (hcur : isCurrentSnapshot (runTraceMoves r₀ ms₁) stateIdx = true)
    (hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms₁)).1 = some st)
    (hmsg : (runTraceMoves r₀ ms₁).getMessageSentAt msgIdx = some t)
    (hparse : parseTrSignalMsg t = some msg) (hver : msg.version = messageVersion)
    (hfind : findRecvChain st.recv msg.ratchetKey = none) (hlow : x25519LowOrder msg.ratchetKey = false)
    (hcons : consumeMessageKey (trDhRatchetState st msg.ratchetKey (runTraceMoves r₀ ms₁).length).2
      msg.counter = some (seed, c'))
    (hspqr : Spqr.spqrRecv (trDhRatchetState st msg.ratchetKey (runTraceMoves r₀ ms₁).length).1.spqr
      msg.pqRatchet spqrMsgIdx = some (spqr', key))
    (hpqSalt : ((((runTraceMoves r₀ ms₁).append (⟨32⟩ : DY.Random.ExecEntryT)).append
      (⟨key⟩ : Network.ExecEntryT)).at? pqIdx : Option Network.ExecEntryT) = some ⟨pqSalt⟩)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
      (trDhRatchetState st msg.ratchetKey (runTraceMoves r₀ ms₁).length).1.peerIk
      (trDhRatchetState st msg.ratchetKey (runTraceMoves r₀ ms₁).length).1.myIk msg.wire)
    (hdec : DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext = some ptTerm)
    (_ht_gam : gamma interpretation S g t = body)
    (hrng_gam : gamma interpretation S g (randTerm (runTraceMoves r₀ ms₁).length 32) = rngBytes)
    (hpt_gam : gamma interpretation S g ptTerm = outPt) (hwho : who[callCount (runVis r₀ ms₁)]? = some me)
    (ht_rep : t ∈ recvRepresentations interpretation r₀ S g ms₁ body) :
    MatchedPrefix interpretation r₀ S who g (ms₁ ++ [.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx false])
      (τ ++ [.recv (wireWhisperTag :: body), .rng rngBytes, .accept outPt]) :=
  matchedPrefix_step_whisper hmp (modelRun_snoc_decrypt me stateIdx msgIdx pqIdx spqrMsgIdx false hmp.2.1 hcur)
    rfl rfl hwho ht_rep
    (by have hnext := decrypt_next_ratchet_eq (wrapped := false) hst hmsg hparse hver hfind hlow hcons hspqr hpqSalt hmac_eq hdec
        dsimp only at hnext
        rw [vis_decrypt_false hnext, hmsg, newRandoms_decRatchet,
          receivedPlaintext_decTailTr (by rw [decRatchetPreTr_length]; omega) (receivedPlaintext_decRatchetPreTr ..),
          exposures_decRatchet]; rfl)
    rfl (by simp [trEntry])
    (.cons ⟨rfl, by simp [trEntry, eventBytes, hrng_gam]⟩ (.cons ⟨rfl, by simp [trEntry, eventBytes, hpt_gam]⟩ .nil))

theorem getLocalState_append_stEntry_at_length (tr₀ : ExecTrace) (me : Participant) (st' : TRState) :
    ((PersistentLocalState.getLocalState me tr₀.length : Traceful TRState).run
      (tr₀.append (⟨⟨me, st'⟩⟩ : StEntry))).1 = some st' := by
  rw [getLocalState_fst, Trace.at?_append]; simp only [↓reduceIte]

theorem isCurrentSnapshot_append_stEntry_at_length (tr₀ : ExecTrace) (me : Participant) (st' : TRState) :
    isCurrentSnapshot (tr₀.append (⟨⟨me, st'⟩⟩ : StEntry)) tr₀.length = true := by
  sym_zeta_simp [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?]; rw [Trace.at?_append]; dsimp only
  rw [show (tr₀.append (⟨⟨me, st'⟩⟩ : StEntry)).length - (tr₀.length + 1) = 0 by rw [length_append']; omega]; rfl

theorem getLocalState_append_stEntry_ne_or_old {tr tr₀ : ExecTrace}
    (hpreserved : ∀ i, (tr₀.at? i : Option StEntry) = (tr.at? i : Option StEntry))
    (me : Participant) (st' : TRState) (q : Participant) (idx : Nat) (st_q : TRState)
    (hget : ((PersistentLocalState.getLocalState q idx : Traceful TRState).run
      (tr₀.append (⟨⟨me, st'⟩⟩ : StEntry))).1 = some st_q) :
    (q = me ∧ idx = tr₀.length ∧ st_q = st') ∨
      ((PersistentLocalState.getLocalState q idx : Traceful TRState).run tr).1 = some st_q := by
  rw [getLocalState_fst] at hget
  by_cases hlt : idx < tr₀.length
  · right; rw [getLocalState_fst]; rwa [at?_append_lt tr₀ _ hlt, hpreserved idx] at hget
  · by_cases heq : idx = tr₀.length
    · left; subst heq; rw [Trace.at?_append] at hget
      by_cases hq : me = q
      · subst hq; simp only [↓reduceIte, Option.some.injEq] at hget; exact ⟨rfl, rfl, hget.symm⟩
      · simp only [hq, ↓reduceIte] at hget; cases hget
    · rw [at?_ge_length (tr₀.append (⟨⟨me, st'⟩⟩ : StEntry)) (by rw [length_append']; omega)] at hget; cases hget

theorem trNsBound_of_append_stEntry {r₀ : ProtocolSetup} {ms₁ ms₂ : List Move} {sent : List HwBytes}
    {tr₀ : ExecTrace} {me : Participant} {st' : TRState}
    (htr : runTraceMoves r₀ ms₂ = tr₀.append (⟨⟨me, st'⟩⟩ : StEntry))
    (hpreserved : ∀ i, (tr₀.at? i : Option StEntry) = ((runTraceMoves r₀ ms₁).at? i : Option StEntry))
    (hns_new : st'.ns.toNat ≤ sent.length) (hns : TRNsBound r₀ ms₁ sent) :
    TRNsBound r₀ ms₂ sent := fun q idx st_q hget =>
  (getLocalState_append_stEntry_ne_or_old hpreserved me st' q idx st_q (htr ▸ hget)).elim
    (fun ⟨_, _, h⟩ => h ▸ hns_new) (hns q idx st_q)

end Symbolic.Swarm.CREF.TR.RecvDec

namespace Symbolic.Swarm.CREF

cref_open
open DY DY.Libsignal DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.TripleRatchet
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.CREF.TR.RecvDec (run_bind_fst run_bind_snd run_bind_pure_val getLocalState_snd
  ensureReceiverChain_run_noRatchet ensureReceiverChain_run_ratchet decRatchetPreTr_length
  decrypt_next_noRatchet_eq decrypt_next_ratchet_eq newRandoms_decNoRatchet newRandoms_decRatchet
  receivedPlaintext_decTailTr receivedPlaintext_decRatchetPreTr trDhRatchetState
  decryptSkipped_next_eq receivedPlaintext_decSkippedTr)

/-! ## Visible-entry kind characterizations -/

/-- Every entry in `exposures tr tr'` has kind `.leak`. -/
theorem exposures_kind_eq_leak {tr tr' : ExecTrace} {v : VisEntry} (hv : v ∈ exposures tr tr') :
    v.kind = .leak := xpl_exposures_kind hv

/-- `decVis` has no `.rng` entry iff `newRandoms tr tr' = []`. -/
theorem newRandoms_eq_nil_iff_no_rng_decVis (tr tr' : ExecTrace) (stateIdx msgIdx : Nat) (wrapped : Bool) :
    (∀ v ∈ decVis tr tr' stateIdx msgIdx wrapped, v.kind ≠ .rng) ↔ newRandoms tr tr' = [] := by
  constructor
  · intro h; cases hnr : newRandoms tr tr' with
    | nil => rfl
    | cons r _ => exact absurd rfl (h (rngEntry r.1) (by unfold decVis; rw [hnr]; simp [List.mem_append]))
  · intro hnr v hv; unfold decVis at hv; rw [hnr] at hv
    simp only [List.map_nil, List.append_nil, List.mem_append] at hv
    rcases hv with hv | hv
    · cases hmsg : tr.getMessageSentAt msgIdx <;> simp [hmsg] at hv; subst hv; rintro ⟨⟩
    · cases hpt : receivedPlaintext tr tr' <;> simp [hpt] at hv; subst hv; rintro ⟨⟩

/-- `(Move.decrypt ...).vis tr` has no `.rng` entry iff `newRandoms tr (m.next tr) = []`. -/
theorem newRandoms_eq_nil_iff_no_rng_vis_decrypt
    (me : Participant) (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool) (tr : ExecTrace) :
    (∀ v ∈ (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).vis tr, v.kind ≠ .rng) ↔
      newRandoms tr ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) = [] := by
  change (∀ v ∈ decVis tr _ stateIdx msgIdx wrapped ++ exposures tr _, v.kind ≠ .rng) ↔ _
  rw [← newRandoms_eq_nil_iff_no_rng_decVis tr _ stateIdx msgIdx wrapped]
  exact ⟨fun h v hv => h v (List.mem_append_left _ hv), fun h v hv =>
    (List.mem_append.mp hv).elim (h v) fun he => by rw [exposures_kind_eq_leak he]; rintro ⟨⟩⟩

/-- `decVis` has an `.accept` entry iff `(receivedPlaintext tr tr').isSome`. -/
theorem accept_in_decVis_iff_receivedPlaintext_isSome (tr tr' : ExecTrace) (stateIdx msgIdx : Nat)
    (wrapped : Bool) :
    (∃ v ∈ decVis tr tr' stateIdx msgIdx wrapped, v.kind = .accept) ↔
      ∃ ptTerm, receivedPlaintext tr tr' = some ptTerm := by
  constructor
  · rintro ⟨v, hv, hkind⟩; unfold decVis at hv; simp only [List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · cases hmsg : tr.getMessageSentAt msgIdx <;> simp [hmsg] at hv; subst hv; cases hkind
    · rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; cases hkind
    · cases hpt : receivedPlaintext tr tr' with
      | none => simp [hpt] at hv
      | some ptTerm => exact ⟨ptTerm, rfl⟩
  · rintro ⟨ptTerm, hpt⟩
    exact ⟨⟨.accept, [ptTerm], .single, none⟩, by unfold decVis; rw [hpt]; simp [List.mem_append], rfl⟩

/-- `(Move.decrypt ...).vis tr` has an `.accept` entry iff `receivedPlaintext` is `some`. -/
theorem accept_in_vis_decrypt_iff_receivedPlaintext_isSome
    (me : Participant) (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool) (tr : ExecTrace) :
    (∃ v ∈ (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).vis tr, v.kind = .accept) ↔
      ∃ ptTerm, receivedPlaintext tr
        ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) = some ptTerm := by
  change (∃ v ∈ decVis tr _ stateIdx msgIdx wrapped ++ exposures tr _, v.kind = .accept) ↔ _
  rw [← accept_in_decVis_iff_receivedPlaintext_isSome _ _ stateIdx msgIdx wrapped]
  exact ⟨fun ⟨v, hv, hk⟩ => (List.mem_append.mp hv).elim (fun h => ⟨v, h, hk⟩)
      (fun he => by rw [exposures_kind_eq_leak he] at hk; cases hk),
    fun ⟨v, hv, hk⟩ => ⟨v, List.mem_append_left _ hv, hk⟩⟩

/-! ## Shared monadic decrypt-inversion helpers -/

namespace XplDecAux

private theorem receiveMessage_run_eq (idx : Nat) (tr : ExecTrace) :
    ((DY.Network.receiveMessage idx).run tr).1 = tr.getMessageSentAt idx ∧
    ((DY.Network.receiveMessage idx).run tr).2.val = tr := by
  simp only [DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1, DY.Trace.getMessageSentAt_eq_1]
  rw [run_bind_fst, run_bind_snd, Traceful.run_mk]
  rcases (tr.at? idx : Option Network.ExecEntryT) with _ | ⟨t⟩ <;>
    exact ⟨by simp -failIfUnchanged only [DY.Traceful.run_eq_1]; try rfl,
      by simp -failIfUnchanged only [DY.Traceful.run_eq_1]; try rfl⟩

private theorem verifyMacAndDecrypt_run_eq (st : TRState) (msg : TRSignalMsg) (pqSalt seed : DY.Bytes)
    (tr : ExecTrace) :
    (((verifyMacAndDecrypt st msg pqSalt seed).run tr).2.val = tr) ∧
    (∀ ptTerm, ((verifyMacAndDecrypt st msg pqSalt seed).run tr).1 = some ptTerm ↔
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg.ciphertext = some ptTerm) := by
  unfold verifyMacAndDecrypt
  by_cases hm : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire
  · simp only [_root_.guard, hm, ↓reduceIte, run_bind_fst, run_bind_snd, Traceful.run_pure, true_and]
    dsimp only [liftM, monadLift, MonadLift.monadLift]
    rcases DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg.ciphertext with _ | pt
    · simp [Traceful.run_mk, Traceful.run_pure]
    · simp only [Traceful.run_mk, Traceful.run_pure]; exact ⟨trivial, fun _ => trivial⟩
  · simp [_root_.guard, hm, run_bind_fst, run_bind_snd, Traceful.run_failure]

/-- Shared inversion of the `sendMessage` -> `receiveMessage` -> `verifyMacAndDecrypt`
monadic tail from `receivedPlaintext = some _`. -/
theorem spqr_mac_of_receivedPlaintext {α : Type} {tr trMid : ExecTrace} (hle : tr.length ≤ trMid.length)
    (hpt_mid : receivedPlaintext tr trMid = none) {st : TRState} {msg : TRSignalMsg}
    {seed key : DY.Bytes} {pqIdx : Nat}
    {cont : DY.Bytes → DY.Bytes → Traceful α} {pt0 : DY.Bytes}
    (hpt : receivedPlaintext tr ((do
        let _ ← DY.Network.sendMessage key
        let pqSalt ← DY.Network.receiveMessage pqIdx
        let ptTerm ← verifyMacAndDecrypt st msg pqSalt seed
        cont pqSalt ptTerm).run trMid).2.val = some pt0) :
    ∃ pqSalt ptTerm,
      ((trMid.append (⟨key⟩ : Network.ExecEntryT)).at? pqIdx : Option Network.ExecEntryT) = some ⟨pqSalt⟩ ∧
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg.ciphertext =
        some ptTerm := by
  let tr_k := trMid.append (⟨key⟩ : Network.ExecEntryT)
  have hpt_k : receivedPlaintext tr tr_k = none := by
    rw [receivedPlaintext_append_of_proj hle _ rfl, hpt_mid]
  rw [run_bind_snd, show ((DY.Network.sendMessage key).run trMid).1 = some trMid.length by
        simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_mk],
      show ((DY.Network.sendMessage key).run trMid).2.val = tr_k by
        simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_mk]; rfl] at hpt
  dsimp only at hpt
  rw [run_bind_snd, (receiveMessage_run_eq pqIdx tr_k).2] at hpt
  rcases hpq : ((DY.Network.receiveMessage pqIdx).run tr_k).1 with _ | pqSalt
  · rw [hpq, hpt_k] at hpt; cases hpt
  rw [hpq] at hpt; dsimp only at hpt
  have hpq_at : (tr_k.at? pqIdx : Option Network.ExecEntryT) = some ⟨pqSalt⟩ := by
    rw [(receiveMessage_run_eq pqIdx tr_k).1] at hpq
    simpa only [DY.Trace.MessageSentAt_eq_1] using (Trace.MessageSentAt_eq_getMessageSentAt pqSalt pqIdx tr_k).mpr hpq
  rw [run_bind_snd, (verifyMacAndDecrypt_run_eq st msg pqSalt seed tr_k).1] at hpt
  rcases hv : ((verifyMacAndDecrypt st msg pqSalt seed).run tr_k).1 with _ | ptTerm
  · rw [hv, hpt_k] at hpt; cases hpt
  obtain ⟨hmac_eq, hdec⟩ := ((verifyMacAndDecrypt_run_eq st msg pqSalt seed tr_k).2 ptTerm).mp hv
  exact ⟨pqSalt, ptTerm, hpq_at, hmac_eq, hdec⟩

/-- Unified inversion of an accepting `Move.decrypt` step into the no-ratchet (`newRandoms = []`)
or DH-ratchet (`newRandoms = [(randTerm tr.length 32, 32)]`) branch. -/
theorem decrypt_invert_of_accept {me : Participant} {stateIdx msgIdx pqIdx : Nat}
    {spqrMsgIdx : UInt32} {wrapped : Bool} {tr : ExecTrace}
    (hacc : ∃ v ∈ (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).vis tr, v.kind = .accept) :
    ∃ (st : TRState) (t : DY.Bytes) (msg : TRSignalMsg) (c' : RecvChain)
      (seed spqr' key pqSalt ptTerm : DY.Bytes),
      ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
      tr.getMessageSentAt msgIdx = some t ∧ parseTrSignalMsg t = some msg ∧
      msg.version = messageVersion ∧
      receivedPlaintext tr ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) = some ptTerm ∧
      ((∃ c : RecvChain,
        recvChainFor st.toDRState msg.ratchetKey = some (c, false) ∧
        findRecvChain st.recv msg.ratchetKey = some c ∧ c.index ≤ msg.counter ∧
        consumeMessageKey c msg.counter = some (seed, c') ∧
        Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) ∧
        ((tr.append (⟨key⟩ : Network.ExecEntryT)).at? pqIdx : Option Network.ExecEntryT) = some ⟨pqSalt⟩ ∧
        msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire ∧
        DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg.ciphertext = some ptTerm ∧
        newRandoms tr ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) = []) ∨
       (∃ (st1 : TRState) (c1 : RecvChain),
        findRecvChain st.recv msg.ratchetKey = none ∧ x25519LowOrder msg.ratchetKey = false ∧
        ((ensureReceiverChain st msg.ratchetKey).run tr).1 = some (st1, c1, true) ∧
        consumeMessageKey c1 msg.counter = some (seed, c') ∧
        Spqr.spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) ∧
        (((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨key⟩ : Network.ExecEntryT)).at? pqIdx :
          Option Network.ExecEntryT) = some ⟨pqSalt⟩ ∧
        msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st1.peerIk st1.myIk msg.wire ∧
        DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv msg.ciphertext = some ptTerm ∧
        newRandoms tr ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) =
          [(randTerm tr.length 32, 32)])) := by
  obtain ⟨_, hpt0⟩ := (accept_in_vis_decrypt_iff_receivedPlaintext_isSome ..).mp hacc
  unfold Move.next Move.act at hpt0; rw [run_bind_pure_val] at hpt0
  sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline] at hpt0
  rw [run_bind_snd, getLocalState_snd] at hpt0
  rcases hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 with _ | st
  · rw [hst, receivedPlaintext_self] at hpt0; cases hpt0
  rw [hst] at hpt0; dsimp only at hpt0
  rw [run_bind_snd, _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.receiveSignalMsg_snd] at hpt0
  rcases hmsg : ((receiveSignalMsg msgIdx).run tr).1 with _ | msg
  · rw [hmsg, receivedPlaintext_self] at hpt0; cases hpt0
  rw [hmsg] at hpt0; dsimp only at hpt0
  obtain ⟨t, ht_sent, hparse, hver⟩ :=
    _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.receiveSignalMsg_some_iff.mp hmsg
  rcases hfind : findRecvChain st.recv msg.ratchetKey with _ | c
  · rcases hlow : x25519LowOrder msg.ratchetKey with _ | _
    · obtain ⟨hens1, hens2⟩ := ensureReceiverChain_run_ratchet tr hfind hlow
      rw [run_bind_snd, hens1, hens2] at hpt0; dsimp only at hpt0
      let st1 := (trDhRatchetState st msg.ratchetKey tr.length).1
      let tr_r := tr.append (⟨32⟩ : DY.Random.ExecEntryT)
      have hpt_r : receivedPlaintext tr tr_r = none := by
        rw [receivedPlaintext_append_of_proj (Nat.le_refl _) _ rfl, receivedPlaintext_self]
      rcases hcons : consumeMessageKey (trDhRatchetState st msg.ratchetKey tr.length).2 msg.counter with _ | ⟨seed, c'⟩
      · rw [hcons] at hpt0; dsimp only at hpt0; rw [Traceful.run_failure, hpt_r] at hpt0; cases hpt0
      rw [hcons] at hpt0; dsimp only at hpt0
      rcases hspqr : Spqr.spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
      · rw [hspqr] at hpt0; dsimp only at hpt0; rw [Traceful.run_failure, hpt_r] at hpt0; cases hpt0
      rw [hspqr] at hpt0; dsimp only at hpt0
      obtain ⟨pqSalt, ptTerm, hpq_at, hmac_eq, hdec⟩ :=
        spqr_mac_of_receivedPlaintext (by simp only [tr_r, length_append']; omega) hpt_r hpt0
      have hnext := decrypt_next_ratchet_eq (wrapped := wrapped) hst ht_sent hparse hver hfind hlow
        hcons hspqr hpq_at hmac_eq hdec
      dsimp only at hnext
      exact ⟨st, t, msg, c', seed, spqr', key, pqSalt, ptTerm, rfl, ht_sent, hparse, hver,
        by rw [hnext]; exact receivedPlaintext_decTailTr (by rw [decRatchetPreTr_length]; omega)
             (receivedPlaintext_decRatchetPreTr tr me st1 msg.ratchetKey key) ..,
        Or.inr ⟨st1, (trDhRatchetState st msg.ratchetKey tr.length).2, hfind, hlow, hens1,
          hcons, hspqr, hpq_at, hmac_eq, hdec, by rw [hnext]; exact newRandoms_decRatchet ..⟩⟩
    · have hens : ((ensureReceiverChain st msg.ratchetKey).run tr).1 = none ∧
          ((ensureReceiverChain st msg.ratchetKey).run tr).2.val = tr := by
        sym_zeta_simp [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
        unfold recvChainFor TRState.toDRState; dsimp only; rw [hfind]; simp [hlow, Traceful.run_failure]
      rw [run_bind_snd, hens.1, hens.2, receivedPlaintext_self] at hpt0; cases hpt0
  · obtain ⟨hens1, hens2⟩ := ensureReceiverChain_run_noRatchet tr hfind
    rw [run_bind_snd, hens1, hens2] at hpt0; dsimp only at hpt0
    rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
    · rw [hcons] at hpt0; dsimp only at hpt0; rw [Traceful.run_failure, receivedPlaintext_self] at hpt0; cases hpt0
    rw [hcons] at hpt0; dsimp only at hpt0
    rcases hspqr : Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
    · rw [hspqr] at hpt0; dsimp only at hpt0; rw [Traceful.run_failure, receivedPlaintext_self] at hpt0; cases hpt0
    rw [hspqr] at hpt0; dsimp only at hpt0
    obtain ⟨pqSalt, ptTerm, hpq_at, hmac_eq, hdec⟩ :=
      spqr_mac_of_receivedPlaintext (Nat.le_refl _) (receivedPlaintext_self tr) hpt0
    have hle : c.index ≤ msg.counter := by
      unfold consumeMessageKey at hcons; by_cases hlt : msg.counter < c.index
      · simp [hlt] at hcons
      · exact UInt32.not_lt.mp hlt
    have hnext := decrypt_next_noRatchet_eq (wrapped := wrapped) hst ht_sent hparse hver hfind
      hcons hspqr hpq_at hmac_eq hdec
    exact ⟨st, t, msg, c', seed, spqr', key, pqSalt, ptTerm, rfl, ht_sent, hparse, hver,
      by rw [hnext]; exact receivedPlaintext_decTailTr (by rw [length_append']; omega)
           (by rw [receivedPlaintext_append_of_proj (Nat.le_refl _) _ rfl, receivedPlaintext_self]) ..,
      Or.inl ⟨c, by unfold recvChainFor TRState.toDRState; dsimp only; rw [hfind],
        hfind, hle, hcons, hspqr, hpq_at, hmac_eq, hdec, by rw [hnext]; exact newRandoms_decNoRatchet ..⟩⟩

end XplDecAux

private theorem accept_vis_of_matched {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {blk : List HwEvents.MachineEvent} {vs : List VisEntry}
    (hmatch : List.Forall₂ (EventMatchesEntry interpretation r S g) blk vs)
    (hacc : ∃ e ∈ blk, eventKind e = .accept) :
    ∃ v ∈ vs, v.kind = .accept := by
  obtain ⟨e, he, hk⟩ := hacc
  obtain ⟨v, hv, hev⟩ := xpl_forall₂_mem_left hmatch e he
  exact ⟨v, hv, hev.1.symm.trans hk⟩

/-- An accepting `Move.decrypt` matched by an `.rng`-free hardware event block `blk` reuses an
existing receiving chain (`recvChainFor st.toDRState msg.ratchetKey = some (c, false)`) without
running `dhRatchetStep`. -/
theorem noRatchet_of_matched
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    {wrapped : Bool} {tr : ExecTrace} {blk : List HwEvents.MachineEvent}
    (hmatch : List.Forall₂ (EventMatchesEntry interpretation r S g) blk
      ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).vis tr))
    (hno_rng : ∀ e ∈ blk, eventKind e ≠ .rng) (hacc : ∃ e ∈ blk, eventKind e = .accept) :
    ∃ (st : TRState) (t : DY.Bytes) (msg : TRSignalMsg) (c c' : RecvChain)
      (seed spqr' key pqSalt ptTerm : DY.Bytes),
      ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
      tr.getMessageSentAt msgIdx = some t ∧ parseTrSignalMsg t = some msg ∧
      msg.version = messageVersion ∧
      recvChainFor st.toDRState msg.ratchetKey = some (c, false) ∧
      findRecvChain st.recv msg.ratchetKey = some c ∧ c.index ≤ msg.counter ∧
      consumeMessageKey c msg.counter = some (seed, c') ∧
      Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) ∧
      ((tr.append (⟨key⟩ : Network.ExecEntryT)).at? pqIdx : Option Network.ExecEntryT) =
        some ⟨pqSalt⟩ ∧
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
        msg.ciphertext = some ptTerm ∧
      receivedPlaintext tr
        ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) = some ptTerm := by
  have hnr : newRandoms tr ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) = [] :=
    (newRandoms_eq_nil_iff_no_rng_vis_decrypt ..).mp fun v hv => by
      obtain ⟨e, he, hev⟩ := xpl_forall₂_mem_right hmatch v hv
      rw [← hev.1]
      exact hno_rng e he
  obtain ⟨st, t, msg, c', seed, spqr', key, pqSalt, ptTerm, hst, ht, hp, hv, hpt, hbr⟩ :=
    XplDecAux.decrypt_invert_of_accept (accept_vis_of_matched hmatch hacc)
  rcases hbr with ⟨c, hrc, hfind, hle, hcons, hspqr, hpq, hmac, hdec, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, hnr1⟩
  · exact ⟨st, t, msg, c, c', seed, spqr', key, pqSalt, ptTerm,
      hst, ht, hp, hv, hrc, hfind, hle, hcons, hspqr, hpq, hmac, hdec, hpt⟩
  · rw [hnr] at hnr1
    cases hnr1

/-- Shared existential payload for an accepting DH-ratchet `Move.decrypt` transition. -/
abbrev RatchetDecryptPayload (me : Participant) (stateIdx msgIdx pqIdx : Nat)
    (spqrMsgIdx : UInt32) (wrapped : Bool) (tr : ExecTrace) (extra : Prop) : Prop :=
  ∃ (st : TRState) (t : DY.Bytes) (msg : TRSignalMsg) (c' : RecvChain)
    (seed spqr' key pqSalt ptTerm : DY.Bytes),
    ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
    tr.getMessageSentAt msgIdx = some t ∧ parseTrSignalMsg t = some msg ∧
    msg.version = messageVersion ∧ findRecvChain st.recv msg.ratchetKey = none ∧
    x25519LowOrder msg.ratchetKey = false ∧
    consumeMessageKey (trDhRatchetState st msg.ratchetKey tr.length).2 msg.counter =
      some (seed, c') ∧
    Spqr.spqrRecv (trDhRatchetState st msg.ratchetKey tr.length).1.spqr msg.pqRatchet
      spqrMsgIdx = some (spqr', key) ∧
    (((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨key⟩ : Network.ExecEntryT)).at? pqIdx :
      Option Network.ExecEntryT) = some ⟨pqSalt⟩ ∧
    msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
      (trDhRatchetState st msg.ratchetKey tr.length).1.peerIk
      (trDhRatchetState st msg.ratchetKey tr.length).1.myIk msg.wire ∧
    DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext = some ptTerm ∧
    receivedPlaintext tr
      ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) = some ptTerm ∧
    extra

/-- An accepting `Move.decrypt` with a `.rng` entry in `m.vis tr` runs `dhRatchetStep`
(`findRecvChain st.recv msg.ratchetKey = none`, `x25519LowOrder msg.ratchetKey = false`) and
succeeds through `consumeMessageKey`, `spqrRecv`, and `verifyMacAndDecrypt`. -/
theorem ratchet_of_rng
    {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool}
    {tr : ExecTrace}
    (hrng : ∃ v ∈ (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).vis tr,
      v.kind = .rng)
    (hacc : ∃ v ∈ (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).vis tr,
      v.kind = .accept) :
    RatchetDecryptPayload me stateIdx msgIdx pqIdx spqrMsgIdx wrapped tr
      (newRandoms tr ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) =
        [(randTerm tr.length 32, 32)]) := by
  obtain ⟨st, t, msg, c', seed, spqr', key, pqSalt, ptTerm, hst, ht, hp, hv, hpt, hbr⟩ :=
    XplDecAux.decrypt_invert_of_accept hacc
  rcases hbr with ⟨_, _, _, _, _, _, _, _, _, hnr0⟩ |
      ⟨st1, c1, hfind, hlow, hens, hcons, hspqr, hpq, hmac, hdec, hnr⟩
  · obtain ⟨v, hv', hvk⟩ := hrng
    exact absurd hvk ((newRandoms_eq_nil_iff_no_rng_vis_decrypt ..).mpr hnr0 v hv')
  · rw [(ensureReceiverChain_run_ratchet tr hfind hlow).1] at hens
    cases hens
    exact ⟨st, t, msg, c', seed, spqr', key, pqSalt, ptTerm,
      hst, ht, hp, hv, hfind, hlow, hcons, hspqr, hpq, hmac, hdec, hpt, hnr⟩

/-- Hardware-block corollary of `ratchet_of_rng`: if `.rng rngBytes ∈ blk` and `blk` contains an
`.accept` event, then `g.σ tr.length 32 = rngBytes` and `Move.decrypt` takes the DH-ratchet
path. -/
theorem ratchet_of_matched
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    {wrapped : Bool} {tr : ExecTrace} {blk : List HwEvents.MachineEvent} {rngBytes : HwBytes}
    (hmatch : List.Forall₂ (EventMatchesEntry interpretation r S g) blk
      ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).vis tr))
    (hrng : .rng rngBytes ∈ blk) (hacc : ∃ e ∈ blk, eventKind e = .accept) :
    g.σ tr.length 32 = rngBytes ∧
    RatchetDecryptPayload me stateIdx msgIdx pqIdx spqrMsgIdx wrapped tr True := by
  obtain ⟨v_rng, hv_rng, hev_rng⟩ := xpl_forall₂_mem_left hmatch _ hrng
  obtain ⟨st, t, msg, c', seed, spqr', key, pqSalt, ptTerm,
      hst, hmsg, hparse, hver, hfind, hlow, hcons, hspqr, hpqSalt, hmac_eq, hdec, hpt, hnr⟩ :=
    ratchet_of_rng ⟨v_rng, hv_rng, hev_rng.1.symm⟩ (accept_vis_of_matched hmatch hacc)
  have hv_eq : v_rng = rngEntry (randTerm tr.length 32) := by
    change v_rng ∈ decVis tr _ stateIdx msgIdx wrapped ++ exposures tr _ at hv_rng
    rcases List.mem_append.mp hv_rng with hv | hv
    · unfold decVis at hv; rw [hnr] at hv
      simp only [List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hv
      rcases hv with (hv | hv) | hv
      · rw [hmsg] at hv; simp at hv; subst hv; cases hev_rng.1
      · exact hv
      · rw [hpt] at hv; simp at hv; subst hv; cases hev_rng.1
    · have h1 := hev_rng.1; rw [exposures_kind_eq_leak hv] at h1; cases h1
  have hσ : g.σ tr.length 32 = rngBytes := by
    have hgam : gamma interpretation S g (randTerm tr.length 32) = rngBytes := by
      simpa [hv_eq, rngEntry, eventBytes] using hev_rng.2
    have hrand : gamma interpretation S g (randTerm tr.length 32) = g.σ tr.length 32 := by
      unfold gamma gamma' randTerm
      rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interpretation S g)]; rfl
    exact hrand.symm.trans hgam
  exact ⟨hσ, st, t, msg, c', seed, spqr', key, pqSalt, ptTerm,
    hst, hmsg, hparse, hver, hfind, hlow, hcons, hspqr, hpqSalt, hmac_eq, hdec, hpt, trivial⟩

/-- If `(Move.decryptSkipped ...).vis tr` has an `.accept` entry, the skipped-key lookup at
`skIdx` hits an unused `TREvent.SkippedKeyStored` matching
`(st.sessionInfo me, msg.ratchetKey, msg.counter)` and decryption succeeds. -/
theorem skippedHit_of_decryptSkipped
    {me : Participant} {stateIdx msgIdx skIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    {wrapped : Bool} {tr : ExecTrace}
    (hacc : ∃ v ∈ (Move.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped).vis tr,
      v.kind = .accept) :
    ∃ (st : TRState) (t : DY.Bytes) (msg : TRSignalMsg) (seed : DY.Bytes)
      (rIdx srcIdx : Nat) (spqr' key pqSalt ptTerm : DY.Bytes),
      ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
      tr.getMessageSentAt msgIdx = some t ∧ parseTrSignalMsg t = some msg ∧
      msg.version = messageVersion ∧
      (tr.at? skIdx : Option (DY.ProtocolEvent.ExecEntryT TREvent)) =
        some ⟨TREvent.SkippedKeyStored (st.sessionInfo me) msg.ratchetKey msg.counter
          seed rIdx srcIdx⟩ ∧
      skippedKeyUsedB tr skIdx = false ∧
      Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) ∧
      ((tr.append (⟨key⟩ : Network.ExecEntryT)).at? pqIdx : Option Network.ExecEntryT) =
        some ⟨pqSalt⟩ ∧
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire ∧
      DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
        msg.ciphertext = some ptTerm ∧
      receivedPlaintext tr
        ((Move.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped).next tr) =
        some ptTerm ∧
      (findRecvChain st.toDRState.recv msg.ratchetKey).isSome = true := by
  obtain ⟨_, hpt0⟩ := (accept_in_decVis_iff_receivedPlaintext_isSome ..).mp (by
    rcases hacc with ⟨v, hv, hk⟩
    change v ∈ decVis tr _ stateIdx msgIdx wrapped ++ exposures tr _ at hv
    exact (List.mem_append.mp hv).elim (fun h => ⟨v, h, hk⟩)
      fun he => by rw [exposures_kind_eq_leak he] at hk; cases hk)
  unfold Move.next Move.act at hpt0
  rw [run_bind_pure_val] at hpt0
  unfold messageDecryptSkipped at hpt0
  rw [run_bind_snd, getLocalState_snd] at hpt0
  rcases hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 with
    _ | st
  · rw [hst, receivedPlaintext_self] at hpt0
    cases hpt0
  rw [hst] at hpt0
  dsimp only at hpt0
  rw [run_bind_snd, _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.receiveSignalMsg_snd] at hpt0
  rcases hmsg : ((receiveSignalMsg msgIdx).run tr).1 with _ | msg
  · rw [hmsg, receivedPlaintext_self] at hpt0
    cases hpt0
  rw [hmsg] at hpt0
  dsimp only at hpt0
  obtain ⟨t, ht_sent, hparse, hver⟩ :=
    _root_.Symbolic.Proofs.Swarm.SharedLowHelpers.receiveSignalMsg_some_iff.mp hmsg
  rw [run_bind_snd,
    show ((DY.getEntry skIdx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr).1 =
      (tr.at? skIdx : Option (DY.ProtocolEvent.ExecEntryT TREvent)) by
        simp [DY.getEntry_eq_1, Traceful.run_mk],
    show ((DY.getEntry skIdx : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr).2.val = tr by
      simp [DY.getEntry_eq_1, Traceful.run_mk]] at hpt0
  rcases hsk : (tr.at? skIdx : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with _ | ⟨⟨ev⟩⟩
  · rw [hsk, receivedPlaintext_self] at hpt0
    cases hpt0
  rw [hsk] at hpt0
  dsimp only at hpt0
  cases ev with
  | SkippedKeyStored s pk n seed rIdx srcIdx =>
    by_cases hg : s = st.sessionInfo me ∧ pk = msg.ratchetKey ∧ n = msg.counter ∧
        (findRecvChain st.toDRState.recv pk).isSome
    · rcases hg with ⟨rfl, rfl, rfl, hfind⟩
      simp only [_root_.guard, hfind, true_and, ↓reduceIte, CompTrace.run_pure_bind_snd] at hpt0
      have hgt2 : ((guardTrace fun tr => !skippedKeyUsedB tr skIdx).run tr).2.val = tr := by
        unfold guardTrace
        cases skippedKeyUsedB tr skIdx <;> simp [Traceful.run_mk]
      rcases hused : skippedKeyUsedB tr skIdx with _ | _
      · rw [run_bind_snd, hgt2,
          show ((guardTrace fun tr => !skippedKeyUsedB tr skIdx).run tr).1 = some () by
            unfold guardTrace; simp [Traceful.run_mk, hused]] at hpt0
        dsimp only at hpt0
        rcases hspqr : Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
        · rw [hspqr] at hpt0
          dsimp only at hpt0
          rw [Traceful.run_failure, receivedPlaintext_self] at hpt0
          cases hpt0
        rw [hspqr] at hpt0
        dsimp only at hpt0
        obtain ⟨pqSalt, ptTerm, hpq_at, hmac_eq, hdec⟩ :=
          XplDecAux.spqr_mac_of_receivedPlaintext (Nat.le_refl _) (receivedPlaintext_self tr) hpt0
        exact ⟨st, t, msg, seed, rIdx, srcIdx, spqr', key, pqSalt, ptTerm,
          rfl, ht_sent, hparse, hver, rfl, rfl, hspqr, hpq_at, hmac_eq, hdec,
          by rw [decryptSkipped_next_eq (wrapped := wrapped) hst ht_sent hparse hver hsk hused
              hspqr hpq_at hmac_eq hdec hfind]
             exact receivedPlaintext_decSkippedTr .., hfind⟩
      · rw [run_bind_snd, hgt2,
          show ((guardTrace fun tr => !skippedKeyUsedB tr skIdx).run tr).1 = none by
            unfold guardTrace; simp [Traceful.run_mk, hused], receivedPlaintext_self] at hpt0
        cases hpt0
    · simp only [_root_.guard, hg, ↓reduceIte, run_bind_snd, Traceful.run_failure,
        receivedPlaintext_self] at hpt0
      cases hpt0
  | _ =>
    dsimp only at hpt0
    rw [Traceful.run_failure, receivedPlaintext_self] at hpt0
    cases hpt0

end Symbolic.Swarm.CREF
