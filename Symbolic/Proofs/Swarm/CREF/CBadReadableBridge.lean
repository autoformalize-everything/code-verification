/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredTraceExplanation -- proof-setup: allow-public-import
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Bytes.AttackerKnowledge
import DY.Trace.BaseAttackerKnowledge
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Set.Operations
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.MatchedPrefix
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.ModelMono
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.CREF.Xpl.Steps
import Symbolic.Proofs.Swarm.CREF.Xpl.StepsMix
import Symbolic.Proofs.Swarm.Compress.CompPres
import Symbolic.Proofs.Swarm.CREF.ModelSplit

/-!
# Step Extension of `RecvCollision`, `ReadFaithful`, and `ExplainsMoves` for Decrypt

Establishes `RecvCollision` invariance under `.attackerSend` of attacker-known terms and extends
`ReadFaithful` and `ExplainsMoves` across `[.attackerSend pqSalt, .attackerSend t] ++ [m]` for an
accepting `decrypt` or `decryptSkipped` move `m`.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF

cref_open

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (MachineEvent)

namespace Sanitize

/-- Clears `wrapped = true` on a `decrypt` or `decryptSkipped` move whose message index `mi` is out
of range on `tr`, leaving `Move.next` and `Move.vis` unchanged so stuck wrapped moves do not report
`prekeyPath? = some true`. -/
@[expose] def clearStuckWrap (tr : ExecTrace) : Move → Move
  | .decrypt me si mi pq sp w =>
    .decrypt me si mi pq sp (w && (tr.getMessageSentAt mi).isSome)
  | .decryptSkipped me si mi k pq sp w =>
    .decryptSkipped me si mi k pq sp (w && (tr.getMessageSentAt mi).isSome)
  | m => m

@[simp] theorem clearStuckWrap_next (tr t : ExecTrace) (m : Move) :
    (clearStuckWrap tr m).next t = m.next t := by cases m <;> rfl

@[simp] theorem clearStuckWrap_vis (tr : ExecTrace) (m : Move) :
    (clearStuckWrap tr m).vis tr = m.vis tr := by
  cases m <;> try rfl
  case decrypt _ _ mi _ _ _ | decryptSkipped _ _ mi _ _ _ _ =>
    rcases hm : tr.getMessageSentAt mi with _ | b
    · simp only [clearStuckWrap, hm, Option.isSome_none, Bool.and_false, Move.vis, decVis]; rfl
    · simp [clearStuckWrap, hm]

@[simp] theorem clearStuckWrap_party? (tr : ExecTrace) (m : Move) :
    (clearStuckWrap tr m).party? = m.party? := by cases m <;> rfl

@[simp] theorem clearStuckWrap_isSetup (tr : ExecTrace) (m : Move) :
    (clearStuckWrap tr m).isSetup = m.isSetup := by cases m <;> rfl

@[simp] theorem clearStuckWrap_peerOk (r : ProtocolSetup) (tr : ExecTrace) (m : Move) :
    (clearStuckWrap tr m).MatchesSetupPeer r ↔ m.MatchesSetupPeer r := by cases m <;> exact Iff.rfl

@[simp] theorem clearStuckWrap_anchored (tr t : ExecTrace) (m : Move) :
    (clearStuckWrap tr m).LogsSessionCompletion t ↔ m.LogsSessionCompletion t := by
  cases m <;> exact Iff.rfl

@[simp] theorem clearStuckWrap_eq_reject (tr : ExecTrace) (m : Move) (ds : List Nat) :
    (clearStuckWrap tr m = .reject ds) ↔ (m = .reject ds) := by cases m <;> simp [clearStuckWrap]

@[simp] theorem clearStuckWrap_stateLoad? (tr : ExecTrace) (m : Move) :
    (clearStuckWrap tr m).stateLoad? = m.stateLoad? := by cases m <;> rfl

@[simp] theorem clearStuckWrap_act (tr : ExecTrace) (m : Move) :
    (clearStuckWrap tr m).act = m.act := by cases m <;> rfl

theorem callCount_pos_of_clearStuckWrap_prekeyPath? {m : Move} {tr : ExecTrace} {promote : Bool}
    (ha : m.LogsSessionCompletion tr) (hp : (clearStuckWrap tr m).prekeyPath? = some promote) :
    0 < callCount (m.vis tr) := by
  rw [xpl_vis_eq]; unfold callCount; rw [List.filter_append, List.length_append]
  cases m <;> simp only [clearStuckWrap, Move.prekeyPath?] at hp
  case bobStart _ _ _ _ _ _ _ shown =>
    obtain ⟨hsh, -⟩ := ha
    obtain ⟨k, rfl⟩ : ∃ k, shown = k + 1 := ⟨shown - 1, by omega⟩
    simp [xpl_ownVis, bobVis]; omega
  case decrypt _ _ mi _ _ _ | decryptSkipped _ _ mi _ _ _ _ =>
    rcases hm : tr.getMessageSentAt mi with _ | b
    · simp [hm] at hp
    · simp [xpl_ownVis, decVis, hm]; omega
  all_goals cases hp

/-- Sanitize a move sequence from initial trace `tr` by applying `clearStuckWrap` at each step's
running trace. -/
@[expose] def sanitizeMoves : ExecTrace → List Move → List Move
  | _, [] => []
  | tr, m :: ms => clearStuckWrap tr m :: sanitizeMoves (m.next tr) ms

@[simp] theorem sanitizeMoves_take (tr : ExecTrace) (ms : List Move) (i : Nat) :
    (sanitizeMoves tr ms).take i = sanitizeMoves tr (ms.take i) := by
  induction ms generalizing tr i with
  | nil => simp [sanitizeMoves]
  | cons m ms ih => cases i with | zero => rfl | succ i => simp [sanitizeMoves, ih]

@[simp] theorem runMoves_sanitizeMoves (tr : ExecTrace) (ms : List Move) :
    runMoves (sanitizeMoves tr ms) tr = runMoves ms tr := by
  induction ms generalizing tr with
  | nil => rfl
  | cons m ms ih => simp [sanitizeMoves, runMoves, ih]

@[simp] theorem runTrace_sanitizeMoves (r : ProtocolSetup) (ms : List Move) :
    runTraceMoves r (sanitizeMoves (setupTrace r) ms) = runTraceMoves r ms := by
  simp [xpl_runTrace_eq]

@[simp] theorem runVis_sanitizeMoves (r : ProtocolSetup) (ms : List Move) :
    runVis r (sanitizeMoves (setupTrace r) ms) = runVis r ms := by
  simp [runVis, runMoves, setupMove_next_nil]

theorem getElem?_sanitizeMoves (tr : ExecTrace) (ms : List Move) (i : Nat) :
    (sanitizeMoves tr ms)[i]? = (ms[i]?).map (clearStuckWrap (runMoves (ms.take i) tr).1) := by
  induction ms generalizing tr i with
  | nil => rfl
  | cons m ms ih => cases i with | zero => rfl | succ i => simp [sanitizeMoves, runMoves, ih]

private theorem getElem?_sanitizeMoves_some {tr : ExecTrace} {ms : List Move} {i : Nat} {m' : Move}
    (hi : (sanitizeMoves tr ms)[i]? = some m') :
    ∃ m, ms[i]? = some m ∧ m' = clearStuckWrap (runMoves (ms.take i) tr).1 m := by
  rw [getElem?_sanitizeMoves] at hi
  rcases hmi : ms[i]? with _ | m
  · simp [hmi] at hi
  · simp only [hmi, Option.map_some, Option.some.injEq] at hi; exact ⟨m, rfl, hi.symm⟩

@[simp] theorem movesAnchored_sanitizeMoves (tr : ExecTrace) (ms : List Move) :
    MovesAnchored (sanitizeMoves tr ms) tr ↔ MovesAnchored ms tr := by
  induction ms generalizing tr with
  | nil => exact Iff.rfl
  | cons m ms ih => simp [sanitizeMoves, MovesAnchored, ih]

@[simp] theorem compromisesCurrentFrom_sanitizeMoves (tr : ExecTrace) (ms : List Move) :
    compromisesCurrentFrom tr (sanitizeMoves tr ms) = compromisesCurrentFrom tr ms := by
  induction ms generalizing tr with
  | nil => rfl
  | cons m ms ih =>
    cases m <;> simp only [sanitizeMoves, clearStuckWrap, compromisesCurrentFrom] <;>
      exact congrArg _ (ih _)

@[simp] theorem ownSaltsFrom_sanitizeMoves (tr : ExecTrace) (ms : List Move) :
    ownSaltsFrom tr (sanitizeMoves tr ms) = ownSaltsFrom tr ms := by
  induction ms generalizing tr with
  | nil => rfl
  | cons m ms ih =>
    cases m <;> simp only [sanitizeMoves, clearStuckWrap, ownSaltsFrom] <;> exact congrArg _ (ih _)

@[simp] theorem honestKeysFrom_sanitizeMoves (tr : ExecTrace) (ms : List Move) :
    honestKeysFrom tr (sanitizeMoves tr ms) = honestKeysFrom tr ms := by
  induction ms generalizing tr with
  | nil => rfl
  | cons m ms ih =>
    cases m <;> simp only [sanitizeMoves, clearStuckWrap, honestKeysFrom] <;>
      exact congrArg _ (ih _)

@[simp] theorem honestSalts_sanitizeMoves (r : ProtocolSetup) (ms : List Move) :
    honestSalts r (sanitizeMoves (setupTrace r) ms) = honestSalts r ms := by simp [honestSalts]

theorem mem_sanitizeMoves {tr : ExecTrace} {ms : List Move} {m' : Move}
    (hm' : m' ∈ sanitizeMoves tr ms) :
    ∃ t m, m ∈ ms ∧ m' = clearStuckWrap t m := by
  induction ms generalizing tr with
  | nil => cases hm'
  | cons m ms ih =>
    rcases List.mem_cons.mp hm' with rfl | hrest
    · exact ⟨tr, m, List.mem_cons_self, rfl⟩
    · obtain ⟨t, m₀, hm₀, rfl⟩ := ih hrest; exact ⟨t, m₀, List.mem_cons_of_mem _ hm₀, rfl⟩

theorem modelRun_sanitizeMoves {r : ProtocolSetup} {ms : List Move} (h : ModelRun r ms) :
    ModelRun r (sanitizeMoves (setupTrace r) ms) := by
  obtain ⟨hsetup, hns, ⟨hreach, hanc, hall⟩, hcomp, hown, hpeer, hstate⟩ := h
  refine ⟨hsetup, fun m' hm' => ?_,
    ⟨by simpa using hreach, (movesAnchored_sanitizeMoves _ _).mpr hanc, fun k => by simpa using hall k⟩,
    by simpa using hcomp, by simpa using hown, fun m' hm' => ?_,
    fun i j mi' mj' p k b hij hi hj hli hok hlj => ?_⟩
  · obtain ⟨_, m, hm, rfl⟩ := mem_sanitizeMoves hm'; simp [hns m hm]
  · obtain ⟨t, m, hm, rfl⟩ := mem_sanitizeMoves hm'; exact (clearStuckWrap_peerOk r t m).mpr (hpeer m hm)
  · obtain ⟨mi, hmi, rfl⟩ := getElem?_sanitizeMoves_some hi
    obtain ⟨mj, hmj, rfl⟩ := getElem?_sanitizeMoves_some hj
    simp only [clearStuckWrap_stateLoad?] at hli hlj
    rw [clearStuckWrap_act, sanitizeMoves_take, runTrace_sanitizeMoves] at hok
    exact hstate i j mi mj p k b hij hmi hmj hli hok hlj

theorem roleFaithful_sanitizeMoves {r : ProtocolSetup} {who : List Participant} {ms : List Move}
    (h : RoleFaithful r who ms) : RoleFaithful r who (sanitizeMoves (setupTrace r) ms) := by
  intro i m' p hi hp
  obtain ⟨m, hmi, rfl⟩ := getElem?_sanitizeMoves_some hi
  simp only [clearStuckWrap_party?, sanitizeMoves_take, runVis_sanitizeMoves] at hp ⊢
  exact h i m p hmi hp

theorem outcomeFaithful_sanitizeMoves {r : ProtocolSetup} {ok : Nat → Bool} {ms : List Move}
    (h : OutcomeFaithful r ok ms) : OutcomeFaithful r ok (sanitizeMoves (setupTrace r) ms) := by
  intro i m' hi
  obtain ⟨m, hmi, rfl⟩ := getElem?_sanitizeMoves_some hi
  simp only [sanitizeMoves_take, runVis_sanitizeMoves, runTrace_sanitizeMoves,
    clearStuckWrap_next, clearStuckWrap_eq_reject]
  exact h i m hmi

@[simp] theorem readColMove_clearStuckWrap {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {pre : List Move} {e : MachineEvent}
    (tr : ExecTrace) (m : Move) :
    MoveReadsCollidingMsg interpretation r S g pre e (clearStuckWrap tr m) ↔
      MoveReadsCollidingMsg interpretation r S g pre e m := by cases m <;> exact Iff.rfl

@[simp] theorem recvCollision_sanitizeMoves_iff {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {t : DY.Bytes} :
    RecvCollision interpretation r S g (sanitizeMoves (setupTrace r) ms) t ↔
      RecvCollision interpretation r S g ms t := by
  unfold RecvCollision
  simp only [runTrace_sanitizeMoves, runVis_sanitizeMoves, honestSalts_sanitizeMoves]

@[simp] theorem readColMove_sanitizeMoves_iff {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {pre : List Move}
    {e : MachineEvent} {m : Move} :
    MoveReadsCollidingMsg interpretation r S g (sanitizeMoves (setupTrace r) pre) e m ↔
      MoveReadsCollidingMsg interpretation r S g pre e m := by
  cases m <;> simp [MoveReadsCollidingMsg]

@[simp] theorem readCollision_sanitizeMoves_iff {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move}
    {τ : List MachineEvent} :
    ReadCollision interpretation r S g (sanitizeMoves (setupTrace r) ms) τ ↔
      ReadCollision interpretation r S g ms τ := by
  constructor
  · rintro ⟨i, τ₁, e, τ₂, m', rfl, hmi, hF₁, hacc, hcol⟩
    obtain ⟨m, hm, rfl⟩ := getElem?_sanitizeMoves_some hmi
    simp only [sanitizeMoves_take, runVis_sanitizeMoves, readColMove_clearStuckWrap,
      readColMove_sanitizeMoves_iff] at hF₁ hcol
    exact ⟨i, τ₁, e, τ₂, m, rfl, hm, hF₁, hacc, hcol⟩
  · rintro ⟨i, τ₁, e, τ₂, m, rfl, hm, hF₁, hacc, hcol⟩
    refine ⟨i, τ₁, e, τ₂, clearStuckWrap (runMoves (ms.take i) (setupTrace r)).1 m, rfl,
      by rw [getElem?_sanitizeMoves, hm]; rfl,
      by simpa [sanitizeMoves_take, runVis_sanitizeMoves] using hF₁, hacc,
      by simpa [sanitizeMoves_take, readColMove_clearStuckWrap, readColMove_sanitizeMoves_iff] using
        hcol⟩

theorem callCount_of_forall₂ {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {τ : List MachineEvent} {vis : List VisEntry}
    (h : List.Forall₂ (EventMatchesEntry interpretation r S g) τ vis) :
    callCount vis = (callStarts τ).length :=
  callCount_eq_callStarts_length h

theorem callCount_take_lt_of_sanitizeMoves_prekeyPath?
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {g : Ghost} {ms : List Move} {acc : List MachineEvent}
    {i : Nat} {m' : Move} {promote : Bool}
    (hm : MatchedPrefix interpretation r S who g ms acc)
    (hi : (sanitizeMoves (setupTrace r) ms)[i]? = some m')
    (hp : m'.prekeyPath? = some promote) :
    callCount (runVis r ((sanitizeMoves (setupTrace r) ms).take i)) < (callStarts acc).length := by
  simp only [sanitizeMoves_take, runVis_sanitizeMoves]
  obtain ⟨m, hmi, rfl⟩ := getElem?_sanitizeMoves_some hi
  rw [← callCount_eq_callStarts_length hm.2.2.2.2.2]
  have hlt := (List.getElem?_eq_some_iff.mp hmi).1
  have hms : ms = ms.take i ++ (m :: ms.drop (i + 1)) := by
    have hdrop : ms.drop i = m :: ms.drop (i + 1) := by
      rw [← List.cons_getElem_drop_succ (h := hlt)]
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hmi; rw [hmi]
    rw [← hdrop, List.take_append_drop]
  have hanc := hm.2.1.2.2.1.2.1; rw [hms] at hanc
  have hanc_m : m.LogsSessionCompletion (runTraceMoves r (ms.take i)) := by
    rw [xpl_runTrace_eq]
    exact (xpl_movesAnchored_append_right (ms.take i) (m :: ms.drop (i + 1)) (setupTrace r) hanc).1
  rw [← xpl_runTrace_eq r (ms.take i)] at hp
  have hpos := callCount_pos_of_clearStuckWrap_prekeyPath? hanc_m hp
  have hvis : runVis r ms = runVis r (ms.take i) ++ (m.vis (runTraceMoves r (ms.take i)) ++
      (runMoves (ms.drop (i + 1)) (m.next (runTraceMoves r (ms.take i)))).2) := by
    conv_lhs => rw [hms]
    rw [runVis_append, runMoves_cons_snd]
  rw [hvis, callCount_append, callCount_append]; omega

@[simp] theorem recvRepresentations_sanitizeMoves (interpretation : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) :
    recvRepresentations interpretation r S g (sanitizeMoves (setupTrace r) ms) =
      recvRepresentations interpretation r S g ms := by
  ext b t; simp [recvRepresentations, runTrace_sanitizeMoves]

@[simp] theorem preKeyRepresentations_sanitizeMoves (interpretation : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) :
    preKeyRepresentations interpretation r S g (sanitizeMoves (setupTrace r) ms) =
      preKeyRepresentations interpretation r S g ms := by
  ext b x; simp [preKeyRepresentations, runTrace_sanitizeMoves]

@[simp] theorem readFaithful_sanitizeMoves_iff {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move}
    {acc : List MachineEvent} :
    ReadFaithful interpretation r S g (sanitizeMoves (setupTrace r) ms) acc ↔
      ReadFaithful interpretation r S g ms acc := by simp [readFaithful_iff]

theorem readFaithful_sanitizeMoves {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move}
    {acc : List MachineEvent} (hrf : ReadFaithful interpretation r S g ms acc) :
    ReadFaithful interpretation r S g (sanitizeMoves (setupTrace r) ms) acc :=
  readFaithful_sanitizeMoves_iff.mpr hrf

end Sanitize

export Sanitize (readFaithful_sanitizeMoves)

end Symbolic.Swarm.CREF

namespace Symbolic.Swarm.CREF

cref_open
open Sanitize
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg parseTrSignalMsg)
open DY.Libsignal.PQXDH (PQXDHEvent PQXDHState)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE TRStE TREvE CEvE Preserves)
open Symbolic.Proofs.DyWP.CompStepWP (preserves_aliceStart)

/-! ## Trace preservation across `.attackerSend` -/

private abbrev TRStEntryB := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)
private abbrev PQStEntryB := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState PQXDHState)

private theorem len_append_net (tr : ExecTrace) (b : DY.Bytes) :
    (tr.append (NetE b)).length = tr.length + 1 := by
  simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem append_two_eq (ms : List Move) (pqSalt t : DY.Bytes) :
    ms ++ [Move.attackerSend pqSalt, Move.attackerSend t] =
      (ms ++ [Move.attackerSend pqSalt]) ++ [Move.attackerSend t] := by simp

theorem runTrace_append_two_attackerSend (r : ProtocolSetup) (ms : List Move) (pqSalt t : DY.Bytes) :
    runTraceMoves r (ms ++ [.attackerSend pqSalt, .attackerSend t]) =
      ((runTraceMoves r ms).append (⟨pqSalt⟩ : Network.ExecEntryT)).append (⟨t⟩ : Network.ExecEntryT) := by
  rw [append_two_eq, TR.runTrace_snoc, TR.runTrace_snoc, b5_attackerSend_next, b5_attackerSend_next]

private theorem runVis_append_two_attackerSend (r : ProtocolSetup) (ms : List Move) (pqSalt t : DY.Bytes) :
    runVis r (ms ++ [.attackerSend pqSalt, .attackerSend t]) = runVis r ms := by
  rw [append_two_eq, TR.runVis_snoc, vis_attackerSend_nil, List.append_nil,
    TR.runVis_snoc, vis_attackerSend_nil, List.append_nil]

theorem storedStates_append_network (r : ProtocolSetup) (tr : ExecTrace) (b : DY.Bytes) :
    storedStates r (tr.append (⟨b⟩ : Network.ExecEntryT)) = storedStates r tr := by
  unfold storedStates newIndices DY.ExecTrace.getLocalStateAt
  rw [len_append_net]
  by_cases hs : (setupTrace r).length ≤ tr.length
  · rw [show tr.length + 1 - (setupTrace r).length = (tr.length - (setupTrace r).length) + 1 by omega,
      ← List.range'_append_1, List.filterMap_append]
    have hcongr : List.filterMap (fun i => ((tr.append (NetE b)).at? i : Option TRStEntryB).map (·.st))
          (List.range' (setupTrace r).length (tr.length - (setupTrace r).length)) =
        List.filterMap (fun i => (tr.at? i : Option TRStEntryB).map (·.st))
          (List.range' (setupTrace r).length (tr.length - (setupTrace r).length)) :=
      List.filterMap_congr fun i hi => by
        rw [List.mem_range'_1] at hi
        rw [at?_of_le (DY.Trace.append_le tr (NetE b)) (by omega)]
    have hlast : ((tr.append (NetE b)).at?
        ((setupTrace r).length + (tr.length - (setupTrace r).length)) : Option TRStEntryB) = none := by
      rw [show (setupTrace r).length + (tr.length - (setupTrace r).length) = tr.length by omega,
        at?_append_length]; rfl
    simp [hcongr, List.range'_one, hlast]
  · simp [show tr.length + 1 - (setupTrace r).length = 0 by omega,
      show tr.length - (setupTrace r).length = 0 by omega]

theorem storedSecrets_append_network (tr : ExecTrace) (b : DY.Bytes) :
    storedSecrets (tr.append (⟨b⟩ : Network.ExecEntryT)) = storedSecrets tr := by
  unfold storedSecrets DY.ExecTrace.getLocalStateAt
  simp only [Option.map_map, Function.comp_def, len_append_net, List.range_succ, List.filterMap_append]
  have hcongr : (List.range tr.length).filterMap
        (fun i => ((tr.append (NetE b)).at? i : Option PQStEntryB).map fun e => serialize e.st) =
      (List.range tr.length).filterMap (fun i => (tr.at? i : Option PQStEntryB).map fun e => serialize e.st) :=
    List.filterMap_congr fun i hi => by rw [at?_of_le (DY.Trace.append_le tr (NetE b)) (List.mem_range.mp hi)]
  have hnone : ((tr.append (NetE b)).at? tr.length : Option PQStEntryB) = none := by
    rw [at?_append_length]; rfl
  simp [hcongr, hnone]

private def trSkippedAt (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tr : ExecTrace) (st : TRState) (msg : TRSignalMsg) (own : List DY.Bytes)
    (i : Nat) : Option TrialCtx :=
  match tr.getEventAt TREvent i with
  | some (.SkippedKeyStored s pk n seed _ _) =>
    if (TripleRatchet.findRecvChain st.toDRState.recv pk).isSome ∧
        gamma interpretation S g pk = gamma interpretation S g msg.ratchetKey ∧ n = msg.counter then
      some { peerIk := st.peerIk, myIk := st.myIk, extra := [],
             ownSalts := if st.sessionInfo s.me = s then own else [], seed? := some seed }
    else none
  | _ => none

theorem whisperTrials_append_network (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) (b : DY.Bytes) (msg : TRSignalMsg) :
    whisperTrials interpretation r S g (tr.append (⟨b⟩ : Network.ExecEntryT)) msg =
      whisperTrials interpretation r S g tr msg := by
  unfold whisperTrials
  split_ifs
  · dsimp only
    have hav : availableStates r (tr.append (NetE b)) = availableStates r tr := by
      unfold availableStates; rw [storedStates_append_network]
    rw [hav]
    refine List.flatMap_congr fun st _ => ?_
    have hown : ownKeys r (tr.append (NetE b)) st msg = ownKeys r tr st msg := by
      unfold ownKeys; rw [hav]
    rw [hown]
    refine congrArg (_ ++ ·) ?_
    change (List.range (tr.append (NetE b)).length).filterMap
        (trSkippedAt interpretation S g (tr.append (NetE b)) st msg (ownKeys r tr st msg)) =
      (List.range tr.length).filterMap (trSkippedAt interpretation S g tr st msg (ownKeys r tr st msg))
    rw [len_append_net, List.range_succ, List.filterMap_append]
    have hcongr : (List.range tr.length).filterMap
          (trSkippedAt interpretation S g (tr.append (NetE b)) st msg (ownKeys r tr st msg)) =
        (List.range tr.length).filterMap (trSkippedAt interpretation S g tr st msg (ownKeys r tr st msg)) :=
      List.filterMap_congr fun i hi => by
        unfold trSkippedAt; rw [getEventAt_append_lt _ tr _ (List.mem_range.mp hi)]
    have hlast : trSkippedAt interpretation S g (tr.append (NetE b)) st msg
        (ownKeys r tr st msg) tr.length = none := by
      unfold trSkippedAt; simp only [DY.Trace.getEventAt_eq_1]; rw [at?_append_length]; rfl
    simp [hcongr, hlast]
  · rfl

private theorem honestKeysFrom_append_attackerSend (tr : ExecTrace) (ms : List Move) (b : DY.Bytes) :
    honestKeysFrom tr (ms ++ [.attackerSend b]) = honestKeysFrom tr ms := by
  induction ms generalizing tr with
  | nil => simp [honestKeysFrom]
  | cons m ms ih => cases m <;> simp [honestKeysFrom, ih]

/-! ## `RecvCollision` invariance across `.attackerSend` -/

private theorem attackerKnows_append_net_iff {tr : ExecTrace} {msg : DY.Bytes}
    (hmsg : msg.AttackerKnows tr) (u : DY.Bytes) :
    u.AttackerKnows (tr.append (NetE msg)) ↔ u.AttackerKnows tr := by
  refine ⟨fun hu => ?_, DY.Bytes.AttackerKnows_le u tr _ (DY.Trace.append_le tr _)⟩
  refine DY.Bytes.AttackerKnows.is_least_fixpoint (fun x => x.AttackerKnows tr) u (tr.append (NetE msg))
    (fun x hx => DY.Bytes.AttackerKnows.prove DY.AttackerKnowledge.attackerKnowledge x tr hx)
    (fun x hx => ?_) hu
  simp only [DY.Bytes.AttackerKnows.baseKnowledge_eq_1, DY.SubAttackerKnowledge.fromPred] at hx
  rw [Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_net] at hx
  exact hx.elim (· ▸ hmsg) (DY.Bytes.AttackerKnows.prove_from_base x tr)

theorem not_recvCollision_append_one_attackerSend_of_known
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ms : List Move} {u t : DY.Bytes} (hu : u.AttackerKnows (runTraceMoves r ms))
    (hnc : ¬ RecvCollision interpretation r S g ms t) :
    ¬ RecvCollision interpretation r S g (ms ++ [.attackerSend u]) t := by
  have htr : runTraceMoves r (ms ++ [.attackerSend u]) = (runTraceMoves r ms).append (NetE u) := by
    rw [TR.runTrace_snoc, b5_attackerSend_next]
  have hvis : runVis r (ms ++ [.attackerSend u]) = runVis r ms := by
    rw [TR.runVis_snoc, vis_attackerSend_nil, List.append_nil]
  have hkn : (fun x : DY.Bytes => x.AttackerKnows (runTraceMoves r (ms ++ [.attackerSend u]))) =
      (fun x : DY.Bytes => x.AttackerKnows (runTraceMoves r ms)) :=
    funext fun x => propext (by rw [htr]; exact attackerKnows_append_net_iff hu x)
  have hsalts : honestSalts r (ms ++ [.attackerSend u]) = honestSalts r ms := by
    unfold honestSalts; rw [honestKeysFrom_append_attackerSend]
  have hpref : prefixTerms r (runTraceMoves r (ms ++ [.attackerSend u]))
      (runVis r (ms ++ [.attackerSend u])) = prefixTerms r (runTraceMoves r ms) (runVis r ms) := by
    unfold prefixTerms principalTerms
    rw [hvis, htr, storedStates_append_network, storedSecrets_append_network]
  intro hc; apply hnc
  unfold RecvCollision at hc ⊢
  cases hp : parseTrSignalMsg t with
  | none =>
    simp only [hp] at hc ⊢
    rw [hkn] at hc
    unfold MemoCollisionOn at hc ⊢; rwa [hpref, hvis] at hc
  | some msg =>
    have hwt : whisperTrials interpretation r S g (runTraceMoves r (ms ++ [.attackerSend u])) msg =
        whisperTrials interpretation r S g (runTraceMoves r ms) msg := by
      rw [htr, whisperTrials_append_network]
    simp only [hp] at hc ⊢
    rw [hkn, hwt, hsalts] at hc
    unfold MemoCollisionOn at hc ⊢; rwa [hpref, hvis] at hc

/-! ## `ReadFaithful` across a decrypt step -/

private theorem mem_zip_decVis_of_kind_recv {tr tr' : ExecTrace} {stateIdx msgIdx : Nat}
    {wrapped : Bool} {t : DY.Bytes} {e₀ e : MachineEvent} {tail_blk : List MachineEvent}
    {v : VisEntry} (ht : tr.getMessageSentAt msgIdx = some t) (hev : (e, v) ∈ (e₀ :: tail_blk).zip
      (decVis tr tr' stateIdx msgIdx wrapped ++ exposures tr tr')) (hvk : v.kind = .recv) :
    e = e₀ ∧ v = ⟨.recv, [t], if wrapped then .preKeyInner (sessionBaseKeys tr stateIdx) else .whisper, none⟩ := by
  rw [decVis_cons_of_getMessageSentAt_some ht, List.cons_append, List.zip_cons_cons, List.mem_cons] at hev
  rcases hev with hhead | htail
  · exact Prod.mk.inj hhead
  · exfalso
    have hv := (List.of_mem_zip htail).2
    rw [List.mem_append, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; cases hvk
    · rcases hp : receivedPlaintext tr tr' with _ | m
      · simp [hp] at hv
      · simp only [hp, Option.map_some, Option.toList_some, List.mem_singleton] at hv; subst hv; cases hvk
    · exact exposures_kind_ne_recv hv hvk

private theorem readFaithful_append_decrypt_step
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g₁ : Ghost}
    {ms : List Move} {acc mid : List MachineEvent} {p : Participant} {stateIdx : Nat} {spqrMsgIdx : UInt32}
    {pqSalt t : DY.Bytes} {tag : BitVec 8} {body b pt : HwBytes} {m : Move}
    (hrf₀ : ReadFaithful interpretation r S g₁ ms acc) (hlen : acc.length = (runVis r ms).length)
    (ht : t ∈ recvRepresentations interpretation r S g₁ ms b)
    (hm : m = Move.decrypt p stateIdx ((runTraceMoves r ms).length + 1) (runTraceMoves r ms).length
            spqrMsgIdx (decide (tag ≠ wireWhisperTag)) ∨
          ∃ skIdx, m = Move.decryptSkipped p stateIdx ((runTraceMoves r ms).length + 1) skIdx
            (runTraceMoves r ms).length spqrMsgIdx (decide (tag ≠ wireWhisperTag)))
    (hrb : (tag = wireWhisperTag ∧ b = body) ∨
      (tag ≠ wireWhisperTag ∧ ∃ pf, parsePreKeyWire (tag :: body) = some pf ∧ b = pf.message)) :
    ReadFaithful interpretation r S g₁ (ms ++ ([.attackerSend pqSalt, .attackerSend t] ++ [m]))
      (acc ++ .recv (tag :: body) :: (mid ++ [.accept pt])) := by
  have hrf₁ : ReadFaithful interpretation r S g₁ (ms ++ [Move.attackerSend pqSalt, Move.attackerSend t]) acc := by
    rw [append_two_eq]; exact readFaithful_snoc_attackerSend (readFaithful_snoc_attackerSend hrf₀)
  have hlen₁ : acc.length = (runVis r (ms ++ [Move.attackerSend pqSalt, Move.attackerSend t])).length := by
    rw [runVis_append_two_attackerSend]; exact hlen
  have hget_t : (runTraceMoves r (ms ++ [Move.attackerSend pqSalt, Move.attackerSend t])).getMessageSentAt
        ((runTraceMoves r ms).length + 1) = some t := by
    rw [runTrace_append_two_attackerSend]
    have hg := TR.RecvDec.getMessageSentAt_attackerSend ((runTraceMoves r ms).append (NetE pqSalt)) t
    rwa [b5_attackerSend_next, len_append_net] at hg
  have ht_ext : t ∈ recvRepresentations interpretation r S g₁
      ((ms ++ [Move.attackerSend pqSalt, Move.attackerSend t]) ++ [m]) b :=
    ⟨DY.Bytes.AttackerKnows_le t _ _ (by rw [List.append_assoc]; exact runTrace_le_append r ms _) ht.1, ht.2⟩
  rw [← List.append_assoc]
  refine readFaithful_append hlen₁ hrf₁ (blk := .recv (tag :: body) :: (mid ++ [.accept pt])) ?_
  rintro ⟨e, v⟩ hev hvk
  rw [runMoves_cons_snd, show (runMoves [] _).2 = [] from rfl, List.append_nil] at hev
  have hev_eq : e = .recv (tag :: body) ∧ v = ⟨.recv, [t], if decide (tag ≠ wireWhisperTag) then
        .preKeyInner (sessionBaseKeys (runTraceMoves r (ms ++ [Move.attackerSend pqSalt,
          Move.attackerSend t])) stateIdx) else .whisper, none⟩ := by
    rcases hm with rfl | ⟨skIdx, rfl⟩ <;> (rw [xpl_vis_eq] at hev; exact mem_zip_decVis_of_kind_recv hget_t hev hvk)
  obtain ⟨rfl, rfl⟩ := hev_eq
  rcases hrb with ⟨rfl, rfl⟩ | ⟨hne_tag, pf, hpf, rfl⟩
  · simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, ReadOKWith]
    exact ht_ext
  · simp only [decide_eq_true hne_tag, ↓reduceIte]
    intro p₀ hp₀; change parsePreKeyWire (tag :: body) = some p₀ at hp₀
    rw [hpf, Option.some.injEq] at hp₀; subst hp₀; exact ht_ext

/-! ## `bobDoneBaseKeys` invariance across non-`bobStart` moves via `CompStepWP` -/

private def rpkT_bdKey (tr : ExecTrace) (i : Nat) : Option DY.Bytes :=
  match tr.getEventAt PQXDHEvent i with
  | some (.BobDone _ _ _ _ _ _ _ ek _ _) => some ek
  | _ => none

private theorem bobDoneBaseKeys_append_other {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (x : E)
    (hx : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj x : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none) :
    bobDoneBaseKeys (tr.append x) = bobDoneBaseKeys tr := by
  change (List.range (tr.append x).length).filterMap (rpkT_bdKey (tr.append x)) =
    (List.range tr.length).filterMap (rpkT_bdKey tr)
  rw [length_append', List.range_succ, List.filterMap_append]
  have hc : (List.range tr.length).filterMap (rpkT_bdKey (tr.append x)) =
      (List.range tr.length).filterMap (rpkT_bdKey tr) :=
    List.filterMap_congr fun i hi => by unfold rpkT_bdKey; rw [getEventAt_append_lt _ tr x (List.mem_range.mp hi)]
  have hn : rpkT_bdKey (tr.append x) tr.length = none := by
    unfold rpkT_bdKey; simp only [DY.Trace.getEventAt_eq_1]; rw [at?_append_length, hx]
  simp [hc, hn]

private theorem bobDoneBaseKeys_append_pq (tr : ExecTrace) (ev : PQXDHEvent)
    (hne : ∀ b a ikB ikA spk pqpk opk ek ct keys, ev ≠ .BobDone b a ikB ikA spk pqpk opk ek ct keys) :
    bobDoneBaseKeys (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = bobDoneBaseKeys tr := by
  change (List.range (tr.append _).length).filterMap (rpkT_bdKey _) = (List.range tr.length).filterMap (rpkT_bdKey tr)
  rw [length_append', List.range_succ, List.filterMap_append]
  have hc : (List.range tr.length).filterMap (rpkT_bdKey (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT PQXDHEvent))) =
      (List.range tr.length).filterMap (rpkT_bdKey tr) :=
    List.filterMap_congr fun i hi => by unfold rpkT_bdKey; rw [getEventAt_append_lt _ tr _ (List.mem_range.mp hi)]
  have hn : rpkT_bdKey (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT PQXDHEvent)) tr.length = none := by
    unfold rpkT_bdKey; simp only [DY.Trace.getEventAt_eq_1]; rw [at?_append_self']
    cases ev <;> first | rfl | exact absurd rfl (hne _ _ _ _ _ _ _ _ _ _)
  simp [hc, hn]

private theorem noBobDone_move (tr : ExecTrace) (m : Move) (hm : m.isSetup = false)
    (hnot_bob : ∀ b a kh regA mh pqIdx spqrMsgIdx shown, m ≠ .bobStart b a kh regA mh pqIdx spqrMsgIdx shown) :
    bobDoneBaseKeys (m.next tr) = bobDoneBaseKeys tr :=
  Symbolic.Proofs.Swarm.Compress.CompPres.preserves_move_inertTR
    (P := fun t => bobDoneBaseKeys t = bobDoneBaseKeys tr) m
    (fun _ h => (bobDoneBaseKeys_append_other _ _ rfl).trans h)
    (fun _ h => (bobDoneBaseKeys_append_other _ _ rfl).trans h)
    (fun _ h => (bobDoneBaseKeys_append_other _ _ rfl).trans h)
    (fun _ _ h => (bobDoneBaseKeys_append_other _ _ rfl).trans h)
    (fun ev hev h => (bobDoneBaseKeys_append_pq _ ev (by cases ev <;> first | exact hev.elim | intro _ _ _ _ _ _ _ _ _ _ h'; cases h')).trans h)
    (fun _ _ _ heq => by rw [heq] at hm; cases hm)
    (fun a b idH regB bh _ _ => preserves_aliceStart
      (Inv := fun t => bobDoneBaseKeys t = bobDoneBaseKeys tr)
      (fun t _ h => (bobDoneBaseKeys_append_other t _ rfl).trans h)
      (fun t _ h => (bobDoneBaseKeys_append_other t _ rfl).trans h)
      (fun t _ _ _ _ _ _ _ _ _ _ h => (bobDoneBaseKeys_append_pq t _ (by rintro _ _ _ _ _ _ _ _ _ _ ⟨⟩)).trans h)
      (fun t _ h => (bobDoneBaseKeys_append_other t _ rfl).trans h)
      (fun t _ h => (bobDoneBaseKeys_append_other t _ rfl).trans h)
      (fun t _ _ h => (bobDoneBaseKeys_append_other t _ rfl).trans h) a b idH regB bh)
    (fun b a kh regA mh pqIdx spqrMsgIdx shown heq =>
      False.elim (hnot_bob b a kh regA mh pqIdx spqrMsgIdx shown heq)) tr rfl

private theorem callCount_append_bridge (u v : List VisEntry) : callCount (u ++ v) = callCount u + callCount v := by
  unfold callCount; rw [List.filter_append, List.length_append]

private theorem callCount_bobStart_pos {b a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles}
    {regA : Nat} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat}
    {spqrMsgIdx : UInt32} {shown : Nat} {tr : ExecTrace}
    (ha : (Move.bobStart b a kh regA mh pqIdx spqrMsgIdx shown).LogsSessionCompletion tr) :
    0 < callCount ((Move.bobStart b a kh regA mh pqIdx spqrMsgIdx shown).vis tr) := by
  obtain ⟨hsh, -⟩ := ha
  obtain ⟨k, rfl⟩ : ∃ k, shown = k + 1 := ⟨shown - 1, by omega⟩
  rw [xpl_vis_eq, callCount_append_bridge]
  dsimp only [xpl_ownVis, bobVis]; unfold callCount
  rw [List.cons_append, List.take_succ_cons, List.filter_cons_of_pos rfl, List.length_cons]; omega

theorem bobDoneBaseKeys_eq_of_callCount_zero : ∀ (L : List Move) (tr : ExecTrace), (∀ m ∈ L, m.isSetup = false) →
      MovesAnchored L tr → callCount (runMoves L tr).2 = 0 →
      bobDoneBaseKeys (runMoves L tr).1 = bobDoneBaseKeys tr ∧
        ∀ m ∈ L, ∀ promote, m.prekeyPath? = some promote → promote = true
  | [], _, _, _, _ => ⟨rfl, fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | m :: L, tr, hns, ⟨ha, hancL⟩, hcc => by
    rw [runMoves_cons_snd, callCount_append_bridge] at hcc
    have hnot_bob : ∀ b a kh regA mh pqIdx spqrMsgIdx shown, m ≠ .bobStart b a kh regA mh pqIdx spqrMsgIdx shown := by
      rintro b a kh regA mh pqIdx spqrMsgIdx shown rfl; have := callCount_bobStart_pos ha; omega
    obtain ⟨ih_bd, ih_pr⟩ := bobDoneBaseKeys_eq_of_callCount_zero L (m.next tr)
      (fun m' hm' => hns m' (List.mem_cons_of_mem m hm')) hancL (by omega)
    refine ⟨ih_bd.trans (noBobDone_move tr m (hns m List.mem_cons_self) hnot_bob), fun m' hm' promote hp => ?_⟩
    rcases List.mem_cons.mp hm' with rfl | hm'
    · cases m' <;> simp only [Move.prekeyPath?] at hp
      case bobStart => exact False.elim (hnot_bob _ _ _ _ _ _ _ _ rfl)
      case decrypt _ _ _ _ _ w => cases w <;> simp at hp; exact hp
      case decryptSkipped _ _ _ _ _ _ w => cases w <;> simp at hp; exact hp
      all_goals cases hp
    · exact ih_pr m' hm' promote hp

/-! ## `ExplainsMoves` across a decrypt step -/

/-- Pre-faithfulness matching obligations (`GhostAndSemMatchSetup`, `ModelRun`, and
`Forall₂ EventMatchesEntry`) for an extended decrypt trace. -/
abbrev RawDecryptMatched (interpretation : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g₁ : Ghost) (ms : List Move) (acc : List MachineEvent) : Prop :=
  GhostAndSemMatchSetup interpretation r S g₁ ∧ ModelRun r ms ∧
    List.Forall₂ (EventMatchesEntry interpretation r S g₁) acc (runVis r ms)

/-- Extends `ExplainsMoves` across `[.attackerSend pqSalt, .attackerSend t] ++ [m]` for an
accepting `decrypt` or `decryptSkipped` move `m`. -/
theorem explains_append_decrypt_step
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {g₁ : Ghost} {ms : List Move} {acc mid : List MachineEvent}
    {p : Participant} {stateIdx : Nat} {spqrMsgIdx : UInt32} {pqSalt t : DY.Bytes}
    {tag : BitVec 8} {body b pt : HwBytes} {m : Move}
    (hf₀ : ExplainsMoves interpretation r S who ok g₁ ms acc)
    (ht : t ∈ recvRepresentations interpretation r S g₁ ms b) (hwho : who[(callStarts acc).length]? = some p)
    (hok : ok (callStarts acc).length = true)
    (hm : m = Move.decrypt p stateIdx ((runTraceMoves r ms).length + 1) (runTraceMoves r ms).length
            spqrMsgIdx (decide (tag ≠ wireWhisperTag)) ∨
          ∃ skIdx, m = Move.decryptSkipped p stateIdx ((runTraceMoves r ms).length + 1) skIdx
            (runTraceMoves r ms).length spqrMsgIdx (decide (tag ≠ wireWhisperTag)))
    (hmid : mid = [] ∨ ∃ d, mid = [.rng d]) (hrb : (tag = wireWhisperTag ∧ b = body ∧
        parsePreKeyWire (wireWhisperTag :: body) = none) ∨
      (tag ≠ wireWhisperTag ∧ ∃ pf, parsePreKeyWire (tag :: body) = some pf ∧ b = pf.message ∧
        (∃ ek ∈ bobDoneBaseKeys (runTraceMoves r ms), ecKey (gamma interpretation S g₁ ek) = pf.baseKey.take 33)))
    (hraw : RawDecryptMatched interpretation r S g₁ (ms ++ ([.attackerSend pqSalt, .attackerSend t] ++ [m]))
      (acc ++ .recv (tag :: body) :: (mid ++ [.accept pt]))) :
    ExplainsMoves interpretation r S who ok g₁ (ms ++ ([.attackerSend pqSalt, .attackerSend t] ++ [m]))
      (acc ++ .recv (tag :: body) :: (mid ++ [.accept pt])) := by
  let pre : List Move := [.attackerSend pqSalt, .attackerSend t]
  let blk : List MachineEvent := .recv (tag :: body) :: (mid ++ [.accept pt])
  have hcs_app : callStarts (acc ++ blk) = callStarts acc ++ [.recv (tag :: body)] := by
    unfold callStarts; rw [List.filter_append]
    exact congrArg (callStarts acc ++ ·) (by rcases hmid with rfl | ⟨d, rfl⟩ <;> rfl)
  have hF₀ := hf₀.1.2.2.2.2.2
  have hcc_ms : callCount (runVis r ms) = (callStarts acc).length := callCount_of_forall₂ hF₀
  have htk2 : (ms ++ (pre ++ [m])).take (ms.length + 2) = ms ++ pre := by
    rw [← List.append_assoc]; exact List.take_left' (by simp [pre])
  have hrf₁ : ReadFaithful interpretation r S g₁ (ms ++ (pre ++ [m])) (acc ++ blk) :=
    readFaithful_append_decrypt_step hf₀.1.2.2.2.2.1 hF₀.length_eq ht hm
      (hrb.elim (fun ⟨h1, h2, _⟩ => Or.inl ⟨h1, h2⟩) (fun ⟨h1, pf, h2, h3, _⟩ => Or.inr ⟨h1, pf, h2, h3⟩))
  refine ⟨⟨hraw.1, hraw.2.1, ?_, ?_, hrf₁, hraw.2.2⟩, ?_⟩
  · -- RoleFaithful
    intro i m' q hi hq_party
    rcases Nat.lt_or_ge i ms.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact hf₀.1.2.2.1 i m' q hi hq_party
    · rw [List.getElem?_append_right hge] at hi
      rcases hidx : i - ms.length with _ | _ | _ | k <;> rw [hidx] at hi <;> simp at hi
      · subst hi; cases hq_party
      · subst hi; cases hq_party
      · subst hi; obtain rfl : i = ms.length + 2 := by omega
        rw [htk2, runVis_append_two_attackerSend, hcc_ms]
        obtain rfl : q = p := by
          rcases hm with rfl | ⟨_, rfl⟩ <;> simp [Move.party?] at hq_party <;> exact hq_party.symm
        exact hwho
  · -- PathFaithful
    intro i m' promote b' pf' hi hpath hcall hparse
    rcases Nat.lt_or_ge i ms.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hcall ⊢
      have hsplit_ms : ms = ms.take i ++ ms.drop i := (List.take_append_drop i ms).symm
      have hvis_split : runVis r ms =
          runVis r (ms.take i) ++ (runMoves (ms.drop i) (runTraceMoves r (ms.take i))).2 := by
        conv_lhs => rw [hsplit_ms]; exact runVis_append r (ms.take i) (ms.drop i)
      have hcc_le : callCount (runVis r (ms.take i)) ≤ (callStarts acc).length := by
        rw [← hcc_ms, hvis_split, callCount_append_bridge]; omega
      rcases Nat.lt_or_eq_of_le hcc_le with hk_lt | hk_eq
      · rw [hcs_app, List.getElem?_append_left hk_lt] at hcall
        exact hf₀.1.2.2.2.1 i m' promote b' pf' hi hpath hcall hparse
      · rw [hcs_app, hk_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, MachineEvent.recv.injEq] at hcall
        subst hcall
        rcases hrb with ⟨rfl, _, hnone⟩ | ⟨_, pf, hpf, _, hek_ms⟩
        · rw [hnone] at hparse; cases hparse
        · rw [hpf, Option.some.injEq] at hparse; subst hparse
          have hcc_drop : callCount (runMoves (ms.drop i) (runTraceMoves r (ms.take i))).2 = 0 := by
            have := congrArg callCount hvis_split
            rw [callCount_append_bridge, hcc_ms, hk_eq] at this; omega
          have hanc_ms := hf₀.1.2.1.2.2.1.2.1; rw [hsplit_ms] at hanc_ms
          obtain ⟨hbd_eq, hpr_true⟩ := bobDoneBaseKeys_eq_of_callCount_zero (ms.drop i) (runTraceMoves r (ms.take i))
            (fun m'' hm'' => hf₀.1.2.1.2.1 m'' (List.mem_of_mem_drop hm''))
            ((b5_movesAnchored_append (ms.take i) (ms.drop i) (setupTrace r)).mp hanc_ms).2 hcc_drop
          rw [show (runMoves (ms.drop i) (runTraceMoves r (ms.take i))).1 = runTraceMoves r ms by
            rw [← runTrace_append, ← hsplit_ms]] at hbd_eq
          have hm'_mem : m' ∈ ms.drop i := by
            have hlt' : 0 < (ms.drop i).length := by simp; omega
            have h0 : (ms.drop i)[0] = m' := by
              simp [Option.some.inj (List.getElem?_eq_getElem hlt ▸ hi)]
            exact h0 ▸ List.getElem_mem hlt'
          rw [← hbd_eq]; exact ⟨fun _ => hek_ms, fun _ => hpr_true m' hm'_mem promote hpath⟩
    · rw [List.getElem?_append_right hge] at hi
      rcases hidx : i - ms.length with _ | _ | _ | k <;> rw [hidx] at hi <;> simp at hi
      · subst hi; cases hpath
      · subst hi; cases hpath
      · subst hi; obtain rfl : i = ms.length + 2 := by omega
        rw [htk2, runVis_append_two_attackerSend, hcc_ms, hcs_app, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, MachineEvent.recv.injEq] at hcall
        subst hcall
        rw [htk2, runTrace_append_two_attackerSend, bobDoneBaseKeys_append_other _ _ rfl,
          bobDoneBaseKeys_append_other _ _ rfl]
        rcases hrb with ⟨rfl, _, hnone⟩ | ⟨hne_tag, pf, hpf, _, hek_ms⟩
        · rw [hnone] at hparse; cases hparse
        · rw [hpf, Option.some.injEq] at hparse; subst hparse
          have hprom : promote = true := by
            rcases hm with rfl | ⟨_, rfl⟩ <;> simp [Move.prekeyPath?, hne_tag] at hpath <;> exact hpath
          exact ⟨fun _ => hek_ms, fun _ => hprom⟩
  · -- OutcomeFaithful
    intro i m' hi
    rcases Nat.lt_or_ge i ms.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hi
      simpa only [List.take_append_of_le_length (Nat.le_of_lt hlt)] using hf₀.2 i m' hi
    · rw [List.getElem?_append_right hge] at hi
      rcases hidx : i - ms.length with _ | _ | _ | k <;> rw [hidx] at hi <;> simp at hi
      · subst hi; obtain rfl : i = ms.length := by omega
        rw [List.take_left, hcc_ms]; exact ⟨(fun _ h => nomatch h), fun _ => hok⟩
      · subst hi; obtain rfl : i = ms.length + 1 := by omega
        have htk1 : (ms ++ (pre ++ [m])).take (ms.length + 1) = ms ++ [.attackerSend pqSalt] := by
          rw [show ms ++ (pre ++ [m]) = (ms ++ [.attackerSend pqSalt]) ++ [.attackerSend t, m] by simp [pre]]
          exact List.take_left' (by simp)
        rw [htk1, TR.runVis_snoc, vis_attackerSend_nil, List.append_nil, hcc_ms]
        exact ⟨(fun _ h => nomatch h), fun _ => hok⟩
      · subst hi; obtain rfl : i = ms.length + 2 := by omega
        rw [htk2, runVis_append_two_attackerSend, hcc_ms]
        exact ⟨(fun _ h => by rcases hm with rfl | ⟨_, rfl⟩ <;> cases h), fun _ => hok⟩

end Symbolic.Swarm.CREF
