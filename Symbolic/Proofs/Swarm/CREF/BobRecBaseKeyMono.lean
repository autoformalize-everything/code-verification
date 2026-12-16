/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredTraceExplanation -- proof-setup: allow-public-import
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Mathlib.Data.List.Basic
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.MatchedPrefix
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Monotonicity and Trace Transport of Bob's Session Base-Key Invariant

Proves monotonicity of `sessionBaseKeys` and `isCurrentSnapshot` along trace extensions, together
with the abstract transport lemmas `bobBaseKeyOn_ext` and `bobBaseKeyOn_start` for `BobBaseKeyOn`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.CREF.Cli.MoveBrkLemmas

open DY (ExecTrace Participant Trace TraceEntryHas)
open DY.PersistentGlobalState.State (ExecEntryT)
open DY.PersistentLocalState (LocalState)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement (bobDoneBaseKeys eventIdx newIndices)
open DY.Libsignal.PQXDH (PQXDHEvent)
open DY.Libsignal.TripleRatchet (TREvent TRState)
open scoped DY.Libsignal.Composed

/-- Whether a `PQXDHEvent` is a quantum-break marker (`BrokenDH` / `BrokenKEM`). -/
@[expose] def isBreakPQEv : PQXDHEvent → Bool
  | .BrokenDH | .BrokenKEM => true
  | _ => false

/-- Any `PQXDHEvent` at trace index `i` is a quantum-break marker. -/
@[expose] def NonSessionPQAt (tr : ExecTrace) (i : Nat) : Prop :=
  ∀ e : DY.ProtocolEvent.ExecEntryT PQXDHEvent,
    tr.at? i = some e → isBreakPQEv e.ev = true

theorem nonSessionPQAt_of_eq_none {tr : ExecTrace} {i : Nat}
    (h : (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none) :
    NonSessionPQAt tr i := fun _ he => by rw [h] at he; cases he

theorem nonSessionPQAt_le {tr₁ tr₂ : ExecTrace} (hle : tr₁ ≤ tr₂) {i : Nat}
    (hi : i < tr₁.length) (h : NonSessionPQAt tr₁ i) : NonSessionPQAt tr₂ i := by
  have hi₂ := Nat.lt_of_lt_of_le hi (Trace.length_le tr₁ tr₂ hle)
  intro e he; apply h e
  simpa only [Trace.at?, hi, hi₂, ↓reduceDIte, Trace.at_le tr₁ tr₂ i hi hle] using he

/-- Appending a break event adds no session state or non-break events on `newIndices`. -/
theorem break_append_noSessionAt (tr : ExecTrace) (ev : PQXDHEvent)
    (hb : isBreakPQEv ev = true) :
    ∀ i ∈ newIndices tr (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT PQXDHEvent)),
      ((tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT PQXDHEvent)).at? i :
          Option (ExecEntryT (LocalState TRState))) = none ∧
        NonSessionPQAt (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT PQXDHEvent)) i ∧
        ((tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT PQXDHEvent)).at? i :
          Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none ∧
        ((tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT PQXDHEvent)).at? i :
          Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) = none := by
  intro i hi
  have hlen : (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT PQXDHEvent)).length =
      tr.length + 1 := by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have hlt : tr.length <
      (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT PQXDHEvent)).length := by omega
  have hi' : i = tr.length := by
    simp only [newIndices, List.mem_range'] at hi; obtain ⟨_, _, rfl⟩ := hi; omega
  subst hi'
  have hat_len :
      (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT PQXDHEvent)).at tr.length hlt =
        TraceEntryHas.inj (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT PQXDHEvent) := by
    simp only [DY.Trace.append_eq_1, DY.Trace.at_eq_2, ↓reduceDIte]
  refine ⟨by simp only [Trace.at?, hlt, ↓reduceDIte, hat_len]; rfl, fun e he => ?_,
    by simp only [Trace.at?, hlt, ↓reduceDIte, hat_len]; rfl,
    by simp only [Trace.at?, hlt, ↓reduceDIte, hat_len]; rfl⟩
  rw [Trace.at?_append] at he; injection he with he'; cases he'; exact hb

theorem nonSessionPQAt_pred_eq_false {tr : ExecTrace} {i : Nat}
    (h : NonSessionPQAt tr i) {e : DY.ProtocolEvent.ExecEntryT PQXDHEvent}
    (he : tr.at? i = some e) {p : PQXDHEvent → Bool}
    (hp : p .BrokenDH = false ∧ p .BrokenKEM = false := by exact ⟨rfl, rfl⟩) :
    p e.ev = false := by
  have hb := h e he
  cases hev : e.ev <;> rw [hev] at hb <;> first | exact hp.1 | exact hp.2 | cases hb

/-- Extending `tr ≤ tr'` with `NonSessionPQAt` on new indices preserves `bobDoneBaseKeys`. -/
theorem bobDoneBaseKeys_eq_of_nonSessionPQExt {tr tr' : ExecTrace} (hle : tr ≤ tr')
    (hnew : ∀ i, tr.length ≤ i → i < tr'.length → NonSessionPQAt tr' i) :
    bobDoneBaseKeys tr' = bobDoneBaseKeys tr := by
  have hlen := Trace.length_le tr tr' hle
  have hpre : ∀ i ∈ List.range tr.length,
      tr'.getEventAt PQXDHEvent i = tr.getEventAt PQXDHEvent i := fun i hi => by
    have hlt := List.mem_range.mp hi
    have hlt' := Nat.lt_of_lt_of_le hlt hlen
    simp only [DY.Trace.getEventAt_eq_1, Trace.at?, hlt, hlt', ↓reduceDIte,
      Trace.at_le tr tr' i hlt hle]
  unfold bobDoneBaseKeys
  rw [show tr'.length = tr.length + (tr'.length - tr.length) by omega, List.range_add,
    List.filterMap_append, List.filterMap_map,
    List.filterMap_congr fun i hi => by rw [hpre i hi]]
  convert List.append_nil _ using 2
  refine List.filterMap_eq_nil_iff.mpr fun k hk => ?_
  have hklt := List.mem_range.mp hk
  simp only [Function.comp_apply, DY.Trace.getEventAt_eq_1]
  cases hat : (tr'.at? (tr.length + k) :
      Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
  | none => rfl
  | some e =>
    dsimp only
    have hb := hnew (tr.length + k) (by omega) (by omega) e hat
    cases hev : e.ev <;> first | rfl | (rw [hev] at hb; cases hb)

/-- Extending `tr ≤ tr'` with `NonSessionPQAt` on new indices gives `eventIdx p = none`. -/
theorem eventIdx_eq_none_of_nonSessionPQExt {tr tr' : ExecTrace}
    {p : PQXDHEvent → Bool} (hle : tr ≤ tr')
    (hnew : ∀ i, tr.length ≤ i → i < tr'.length → NonSessionPQAt tr' i)
    (hp : p .BrokenDH = false ∧ p .BrokenKEM = false := by exact ⟨rfl, rfl⟩) :
    eventIdx p tr tr' = none := by
  have hlen := Trace.length_le tr tr' hle
  unfold eventIdx newIndices
  refine List.find?_eq_none.mpr fun i hi => ?_
  have hi' := List.mem_range'_1.mp hi
  simp only [DY.Trace.getEventAt_eq_1]
  cases hat : (tr'.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
  | none => simp
  | some e =>
    simp [nonSessionPQAt_pred_eq_false (hnew i hi'.1 (by omega)) hat hp]

end Symbolic.Proofs.Swarm.CREF.Cli.MoveBrkLemmas

namespace Symbolic.Swarm.CREF

open DY
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.TripleRatchet (TREvent TRState)
open DY.Libsignal.PQXDH (PQXDHEvent)
open CryptoProofLib.Refinement (ExternInterpretation)

/-- The participant a move acts for, if any. -/
@[expose] def moveActor : Move → Option Participant
  | .setup .. => none
  | .aliceStart a .. => some a
  | .bobStart b .. => some b
  | .encrypt me .. => some me
  | .encryptAbort me _ => some me
  | .encryptFail me .. => some me
  | .decrypt me .. => some me
  | .decryptSkipped me .. => some me
  | .reject _ => none
  | .compromiseIK p _ => some p
  | .compromiseSPK b _ => some b
  | .compromisePQSPK b _ => some b
  | .compromiseOPK b _ => some b
  | .exposeKey me .. => some me
  | .exposeSpqr me _ => some me
  | .exposeSkipped _ => none
  | .attackerSend _ => none
  | .brkDH => none
  | .brkKEM => none

/-- The actor associated with each visible entry of `runMoves ms tr`, in trace order. -/
@[expose] def visActorsFrom : List Move → ExecTrace → List (Option Participant)
  | [], _ => []
  | m :: ms, tr => List.replicate (m.vis tr).length (moveActor m) ++ visActorsFrom ms (m.next tr)

theorem visActorsFrom_append : ∀ (ms δ : List Move) (tr : ExecTrace),
      visActorsFrom (ms ++ δ) tr = visActorsFrom ms tr ++ visActorsFrom δ (runMoves ms tr).1
  | [], _, _ => rfl
  | m :: ms, δ, tr => by
    simp only [List.cons_append, visActorsFrom, runMoves, visActorsFrom_append ms δ (m.next tr), List.append_assoc]

/-- Two optional actor tags agree when equal or when at least one is `none`. -/
@[expose] def ActorAgrees (a l : Option Participant) : Prop := a = none ∨ l = none ∨ a = l

/-- `P` holds at every move of `δ` from the trace at which that move executes. -/
@[expose] def MovesFrom (P : ExecTrace → Move → Prop) : ExecTrace → List Move → Prop
  | _, [] => True
  | tr, m :: δ => P tr m ∧ MovesFrom P (m.next tr) δ

theorem movesFrom_append (P : ExecTrace → Move → Prop) : ∀ (ms δ : List Move) (tr : ExecTrace),
      MovesFrom P tr (ms ++ δ) ↔ MovesFrom P tr ms ∧ MovesFrom P (runMoves ms tr).1 δ
  | [], _, _ => by simp [MovesFrom, runMoves]
  | m :: ms, δ, tr => by
    simp only [List.cons_append, MovesFrom, runMoves, movesFrom_append P ms δ (m.next tr), and_assoc]

theorem movesFrom_mono {P Q : ExecTrace → Move → Prop} (hPQ : ∀ tr m, P tr m → Q tr m) :
    ∀ (tr : ExecTrace) (δ : List Move), MovesFrom P tr δ → MovesFrom Q tr δ
  | _, [], _ => trivial
  | tr, m :: δ, ⟨h, hδ⟩ => ⟨hPQ tr m h, movesFrom_mono hPQ (m.next tr) δ hδ⟩

/-- Every new trace index produced by `m` from `tr` holds no stored `TRState`, no session-related
`PQXDHEvent` (`NonSessionPQAt`), no `TREvent`, and no `ComposedEvent`. -/
@[expose] def NoSessionEffect (tr : ExecTrace) (m : Move) : Prop :=
  ∀ i ∈ newIndices tr (m.next tr), ((m.next tr).at? i : Option (PersistentGlobalState.State.ExecEntryT
        (PersistentLocalState.LocalState TRState))) = none ∧
      Symbolic.Proofs.Swarm.CREF.Cli.MoveBrkLemmas.NonSessionPQAt (m.next tr) i ∧
      ((m.next tr).at? i : Option (ProtocolEvent.ExecEntryT TREvent)) = none ∧
      ((m.next tr).at? i : Option (ProtocolEvent.ExecEntryT ComposedEvent)) = none

/-- `m` acts for `p` or has no actor. -/
@[expose] def ActorIn (p : Participant) (m : Move) : Prop := moveActor m = none ∨ moveActor m = some p

/-- `m` emits no visible entries and satisfies `NoSessionEffect tr m`. -/
@[expose] def InvisibleNoEffect (tr : ExecTrace) (m : Move) : Prop := m.vis tr = [] ∧ NoSessionEffect tr m

/-! ## Call-Block Hypotheses -/

/-- Split form of `MatchedPrefix` for a call block `blk` explained by moves `δ` after `(ms₀, acc)`. -/
structure XplBlock (interpretation : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (who : List Participant) (g : Ghost) (ms₀ δ : List Move) (acc blk : List MachineEvent) : Prop where
  pre : MatchedPrefix interpretation r S who g ms₀ acc
  run : ModelRun r (ms₀ ++ δ)
  matched : List.Forall₂ (EventMatchesEntry interpretation r S g) blk (runMoves δ (runTraceMoves r ms₀)).2

/-- Every visible entry produced by `δ` from `tr` comes from a move acting for `p` or for nobody. -/
@[expose] def DeltaFaithful (p : Participant) (tr : ExecTrace) (δ : List Move) : Prop :=
  ∀ a ∈ visActorsFrom δ tr, ActorAgrees a (some p)

theorem xpl_forall₂_append_split {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {m₁ m₂ : List β}, l₁.length = m₁.length →
      List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) → List.Forall₂ R l₁ m₁ ∧ List.Forall₂ R l₂ m₂
  | [], _, [], _, _, h => ⟨.nil, h⟩
  | [], _, _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, _, [], _, hlen, _ => by simp at hlen
  | _ :: _, _, _ :: _, _, hlen, .cons hab h =>
    have ⟨h1, h2⟩ := xpl_forall₂_append_split (by simpa using hlen) h
    ⟨.cons hab h1, h2⟩

/-! ## Move Kinds and Inversion Conclusions -/

/-- Moves that can explain a whisper `recv_wire` call. -/
@[expose] def RecvKind : Move → Prop
  | .decrypt .. | .decryptSkipped .. | .reject _ => True
  | _ => False

/-- Moves that can explain a `recv_prekey` call. -/
@[expose] def RpkKind : Move → Prop
  | .bobStart .. | .decrypt .. | .decryptSkipped .. | .reject _ => True
  | _ => False

/-- Encrypt-family moves (`encrypt`, `encryptAbort`, `encryptFail`). -/
@[expose] def SendKind : Move → Prop
  | .encrypt .. | .encryptAbort .. | .encryptFail .. => True
  | _ => False

/-- Moves that can explain a `session_initiate` call. -/
@[expose] def IniKind : Move → Prop
  | .aliceStart .. | .reject _ | .attackerSend _ => True
  | _ => False

/-- Compromise and key-exposure moves. -/
@[expose] def LeakKind : Move → Prop
  | .compromiseIK .. | .compromiseSPK .. | .compromisePQSPK .. | .compromiseOPK ..
  | .exposeKey .. | .exposeSpqr .. | .exposeSkipped _ => True
  | _ => False

/-- Decrypt or skipped-key decrypt move acting for `p`. -/
@[expose] def DecryptBy (p : Participant) : Move → Prop
  | .decrypt me .. | .decryptSkipped me .. => me = p
  | _ => False

/-- `Move.bobStart` acting for `p`. -/
@[expose] def BobStartBy (p : Participant) : Move → Prop
  | .bobStart b .. => b = p
  | _ => False

/-- Decomposition of `δ` into one move `m` satisfying `Q` surrounded by `InvisibleNoEffect` moves. -/
@[expose] def OneMove (Q : ExecTrace → Move → Prop) (tr : ExecTrace) (δ : List Move) : Prop :=
  ∃ pre m post, δ = pre ++ m :: post ∧ MovesFrom InvisibleNoEffect tr pre ∧ Q (runMoves pre tr).1 m ∧
    MovesFrom InvisibleNoEffect (m.next (runMoves pre tr).1) post

end Symbolic.Swarm.CREF

namespace Symbolic.Swarm.CREF

open DY
open DY.Libsignal
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.COMPOSED.CompTrace (TRStEntry getLocalState_tr_fst at?_le_some)
open DY.Libsignal.TripleRatchet (TRState isCurrentSnapshot SessionInfo)

/-- For every current Bob snapshot `stateIdx` on `runTraceMoves r ms`, Bob's held session record
has `current.aliceBaseKey = ecKey (gamma interpretation S g ek)` for some `ek` in
`sessionBaseKeys (runTraceMoves r ms) stateIdx`. -/
@[expose] def BobRecordBaseKeyInSession (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) (records : Participant → Option HwBytes) : Prop :=
  ∀ rr, records r.bob = some (recordBytes rr) →
  ∀ (stateIdx : Nat) (st : TRState),
    ((PersistentLocalState.getLocalState r.bob stateIdx :
        Traceful TRState).run (runTraceMoves r ms)).1 = some st →
    isCurrentSnapshot (runTraceMoves r ms) stateIdx = true →
    ∃ ek ∈ sessionBaseKeys (runTraceMoves r ms) stateIdx,
      rr.current.aliceBaseKey = ecKey (gamma interpretation S g ek)

/-- Trace-parametric form of `BobRecordBaseKeyInSession` for a fixed base key `abk` on trace `tr`. -/
@[expose] def BobBaseKeyOn (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (bob : Participant) (tr : ExecTrace) (abk : HwBytes) : Prop :=
  ∀ (stateIdx : Nat) (st : TRState),
    ((PersistentLocalState.getLocalState bob stateIdx : Traceful TRState).run tr).1 = some st →
    isCurrentSnapshot tr stateIdx = true →
    ∃ ek ∈ sessionBaseKeys tr stateIdx, abk = ecKey (gamma interpretation S g ek)

theorem bobRecordBaseKeyInSession_of_none {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {records : Participant → Option HwBytes}
    (h : records r.bob = none) : BobRecordBaseKeyInSession interpretation r S g ms records := by
  intro rr hrr; rw [h] at hrr; cases hrr

private theorem bks_at?_of_le {E : Type} [ExecTraceTypes.Has E] {tr tr' : ExecTrace}
    (hle : tr ≤ tr') {i : Nat} (hi : i < tr.length) :
    (tr'.at? i : Option E) = (tr.at? i : Option E) := by
  have hi' : i < tr'.length := Nat.lt_of_lt_of_le hi (Trace.length_le tr tr' hle)
  simp only [Trace.at?, hi, hi', ↓reduceDIte]
  rw [← Trace.at_le tr tr' i hi hle]

theorem bks_lt_length_of_at? {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {i : Nat} {x : E}
    (h : (tr.at? i : Option E) = some x) : i < tr.length := by
  by_contra hi
  simp only [Trace.at?, hi, ↓reduceDIte] at h
  cases h

theorem bks_getEventAt_of_le (Ev : Type) [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    {tr tr' : ExecTrace} (hle : tr ≤ tr') {i : Nat} (hi : i < tr.length) :
    tr'.getEventAt Ev i = tr.getEventAt Ev i := by
  simp only [DY.Trace.getEventAt_eq_1]; rw [bks_at?_of_le hle hi]

theorem bks_lt_length_of_getEventAt (Ev : Type) [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {i : Nat} {ev : Ev} (h : tr.getEventAt Ev i = some ev) : i < tr.length := by
  simp only [DY.Trace.getEventAt_eq_1] at h
  rcases he : (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT Ev)) with _ | e
  · rw [he] at h; cases h
  · exact bks_lt_length_of_at? he

theorem bks_getLocalState_of_stored {p : Participant} {st : TRState} {i : Nat} {tr : ExecTrace}
    (h : (tr.at? i : Option TRStEntry) = some ⟨⟨p, st⟩⟩) :
    ((PersistentLocalState.getLocalState p i : Traceful TRState).run tr).1 = some st := by
  rw [getLocalState_tr_fst, h]; simp

theorem bks_stored_of_getLocalState {p : Participant} {st : TRState} {i : Nat} {tr : ExecTrace}
    (h : ((PersistentLocalState.getLocalState p i : Traceful TRState).run tr).1 = some st) :
    (tr.at? i : Option TRStEntry) = some ⟨⟨p, st⟩⟩ := by
  rw [getLocalState_tr_fst] at h
  rcases hat : (tr.at? i : Option TRStEntry) with _ | ⟨⟨q, st'⟩⟩ <;> rw [hat] at h
  · cases h
  · dsimp only at h
    split at h
    · next hq => subst hq; injection h with h; subst h; rfl
    · cases h

/-- Base keys collected by `sessionBaseKeys` for a given `SessionInfo`. -/
@[expose] def sbkOf (tr : ExecTrace) (s : SessionInfo) : List DY.Bytes :=
  (List.range tr.length).filterMap fun i =>
    match tr.getEventAt ComposedEvent i with
    | some (.HandshakeSession s' d) =>
      if s' = s then
        match tr.getEventAt PQXDH.PQXDHEvent d with
        | some (.BobDone _ _ _ _ _ _ _ ek _ _) => some ek
        | _ => none
      else none
    | none => none

theorem sessionBaseKeys_eq_sbkOf {tr : ExecTrace} {i : Nat} {p : Participant} {st : TRState}
    (h : (tr.at? i : Option TRStEntry) = some ⟨⟨p, st⟩⟩) :
    sessionBaseKeys tr i = sbkOf tr (st.sessionInfo p) := by
  unfold sessionBaseKeys DY.ExecTrace.getLocalStateAt DY.Libsignal.Composed.Refinement.sessionHandshakeEvents sbkOf
  rw [h, Option.map_some]
  dsimp only
  rw [List.filterMap_filterMap]
  have hcongr : ∀ (l : List Nat) (f g : Nat → Option DY.Bytes),
      (∀ j ∈ l, f j = g j) → l.filterMap f = l.filterMap g := by
    intro l f g hfg
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, hfg x (.head _), ih (fun j hj => hfg j (.tail _ hj))]
  refine hcongr _ _ _ fun j _ => ?_
  cases tr.getEventAt ComposedEvent j with
  | none => rfl
  | some ev =>
    cases ev with
    | HandshakeSession s' d =>
      by_cases hs : s' = st.sessionInfo p
      · simp only [hs, ↓reduceIte]
        cases tr.getEventAt PQXDH.PQXDHEvent d with
        | none => rfl
        | some ev' => cases ev' <;> rfl
      · simp only [hs, ↓reduceIte]; rfl

theorem sbkOf_mono {tr tr' : ExecTrace} (hle : tr ≤ tr') (s : SessionInfo) : sbkOf tr s ⊆ sbkOf tr' s := by
  intro ek hek
  unfold sbkOf at hek ⊢
  obtain ⟨i, hi, hfind⟩ := List.mem_filterMap.mp hek
  have hi' : i < tr.length := List.mem_range.mp hi
  refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr (Nat.lt_of_lt_of_le hi' (Trace.length_le tr tr' hle)), ?_⟩
  rw [bks_getEventAt_of_le ComposedEvent hle hi']
  rcases hev : tr.getEventAt ComposedEvent i with _ | ⟨s', d⟩ <;> rw [hev] at hfind
  · cases hfind
  · dsimp only at hfind ⊢
    by_cases hs : s' = s
    · simp only [hs, ↓reduceIte] at hfind ⊢
      rcases hpq : tr.getEventAt PQXDH.PQXDHEvent d with _ | ev <;> rw [hpq] at hfind
      · cases hfind
      · rw [bks_getEventAt_of_le PQXDH.PQXDHEvent hle (bks_lt_length_of_getEventAt PQXDH.PQXDHEvent hpq), hpq]
        exact hfind
    · simp only [hs, ↓reduceIte] at hfind
      cases hfind

theorem sessionBaseKeys_mono {tr tr' : ExecTrace} (hle : tr ≤ tr') (i : Nat) :
    sessionBaseKeys tr i ⊆ sessionBaseKeys tr' i := by
  rcases hat : (tr.at? i : Option TRStEntry) with _ | ⟨⟨p, st⟩⟩
  · unfold sessionBaseKeys DY.ExecTrace.getLocalStateAt; rw [hat]; exact List.nil_subset _
  · rw [sessionBaseKeys_eq_sbkOf hat, sessionBaseKeys_eq_sbkOf (at?_le_some hle hat)]
    exact sbkOf_mono hle _

theorem sessionBaseKeys_subset_of_sinfo {tr tr' : ExecTrace} (hle : tr ≤ tr') {i j : Nat}
    {p q : Participant} {st st' : TRState} (hi : (tr.at? i : Option TRStEntry) = some ⟨⟨p, st⟩⟩)
    (hj : (tr'.at? j : Option TRStEntry) = some ⟨⟨q, st'⟩⟩) (hs : st.sessionInfo p = st'.sessionInfo q) :
    sessionBaseKeys tr i ⊆ sessionBaseKeys tr' j := by
  rw [sessionBaseKeys_eq_sbkOf hi, sessionBaseKeys_eq_sbkOf hj, ← hs]
  exact sbkOf_mono hle _

theorem isCurrentSnapshot_of_le_of_lt {tr tr' : ExecTrace} (hle : tr ≤ tr') {i : Nat}
    (hi : i < tr.length) (h : isCurrentSnapshot tr' i = true) : isCurrentSnapshot tr i = true := by
  sym_zeta_simp [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?] at h ⊢
  rw [bks_at?_of_le hle hi] at h
  rcases hat : (tr.at? i : Option TRStEntry) with _ | e <;> rw [hat] at h
  · cases h
  · dsimp only at h ⊢
    rw [List.all_eq_true] at h ⊢
    intro j hj
    have hj' := List.mem_range'_1.mp hj
    have hjlt : j < tr.length := by omega
    have := h j (List.mem_range'_1.mpr ⟨hj'.1, by have := Trace.length_le tr tr' hle; omega⟩)
    rw [bks_at?_of_le hle hjlt] at this
    exact this

theorem isCurrentSnapshot_false_of_later {tr : ExecTrace} {i j : Nat} {p : Participant}
    {st st' : TRState} (hi : (tr.at? i : Option TRStEntry) = some ⟨⟨p, st⟩⟩)
    (hj : (tr.at? j : Option TRStEntry) = some ⟨⟨p, st'⟩⟩) (hij : i < j)
    (hrole : st'.initiator = st.initiator) : isCurrentSnapshot tr i = false := by
  have hjlt := bks_lt_length_of_at? hj
  sym_zeta_simp [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?]
  rw [hi]
  dsimp only
  rw [Bool.eq_false_iff]
  intro h
  rw [List.all_eq_true] at h
  have := h j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rw [hj] at this
  simp [hrole] at this

/-- Every Bob snapshot stored at index `≥ tr.length` in `tr'` shares `sessionInfo` with some
current Bob snapshot in `tr`. -/
@[expose] def NewBobSinfo (bob : Participant) (tr tr' : ExecTrace) : Prop :=
  ∀ (j : Nat) (st : TRState), tr.length ≤ j → (tr'.at? j : Option TRStEntry) = some ⟨⟨bob, st⟩⟩ →
    ∃ (k₀ : Nat) (st₀ : TRState), (tr.at? k₀ : Option TRStEntry) = some ⟨⟨bob, st₀⟩⟩ ∧
      isCurrentSnapshot tr k₀ = true ∧ st₀.sessionInfo bob = st.sessionInfo bob

theorem newBobSinfo_of_noNewSt {bob : Participant} {tr tr' : ExecTrace}
    (h : ∀ j, tr.length ≤ j → (tr'.at? j : Option TRStEntry) = none) : NewBobSinfo bob tr tr' := by
  intro j st hj hat
  rw [h j hj] at hat
  cases hat

/-- Transports `BobBaseKeyOn` along `tr ≤ tr'` under `NewBobSinfo`. -/
theorem bobBaseKeyOn_ext {interpretation : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {bob : Participant} {tr tr' : ExecTrace} {abk : HwBytes} (hle : tr ≤ tr')
    (hnew : NewBobSinfo bob tr tr') (h : BobBaseKeyOn interpretation S g bob tr abk) :
    BobBaseKeyOn interpretation S g bob tr' abk := by
  intro k st hst hcur
  have hat := bks_stored_of_getLocalState hst
  by_cases hk : k < tr.length
  · rw [bks_at?_of_le hle hk] at hat
    obtain ⟨ek, hek, heq⟩ := h k st (bks_getLocalState_of_stored hat) (isCurrentSnapshot_of_le_of_lt hle hk hcur)
    exact ⟨ek, sessionBaseKeys_mono hle k hek, heq⟩
  · obtain ⟨k₀, st₀, hat₀, hcur₀, hs⟩ := hnew k st (Nat.le_of_not_lt hk) hat
    obtain ⟨ek, hek, heq⟩ := h k₀ st₀ (bks_getLocalState_of_stored hat₀) hcur₀
    exact ⟨ek, sessionBaseKeys_subset_of_sinfo hle hat₀ hat hs hek, heq⟩

/-- Establishes `BobBaseKeyOn` for `ecKey (gamma interpretation S g ek)` on `tr'` when every Bob
snapshot is a responder snapshot, at least one new Bob snapshot is stored at index `≥ tr.length`,
and every new Bob snapshot contains `ek` in `sessionBaseKeys`. -/
theorem bobBaseKeyOn_start {interpretation : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {bob : Participant} {tr tr' : ExecTrace} {ek : DY.Bytes}
    (hrole : ∀ (i : Nat) (st : TRState), (tr'.at? i : Option TRStEntry) = some ⟨⟨bob, st⟩⟩ → st.initiator = false)
    (hex : ∃ (j : Nat) (st : TRState), tr.length ≤ j ∧ (tr'.at? j : Option TRStEntry) = some ⟨⟨bob, st⟩⟩)
    (hnew : ∀ (j : Nat) (st : TRState), tr.length ≤ j →
      (tr'.at? j : Option TRStEntry) = some ⟨⟨bob, st⟩⟩ → ek ∈ sessionBaseKeys tr' j) :
    BobBaseKeyOn interpretation S g bob tr' (ecKey (gamma interpretation S g ek)) := by
  intro k st hst hcur
  have hat := bks_stored_of_getLocalState hst
  by_cases hk : k < tr.length
  · exfalso
    obtain ⟨j, st', hj, hatj⟩ := hex
    rw [isCurrentSnapshot_false_of_later hat hatj (by omega)
      (by rw [hrole _ _ hatj, hrole _ _ hat])] at hcur
    cases hcur
  · exact ⟨ek, hnew k st (Nat.le_of_not_lt hk) hat, rfl⟩

/-! ## Frame Preservation Across `NoSessionEffect` Blocks -/

private theorem bksF_noNewSt_of_noSessionEffect {tr : ExecTrace} {m : Move} (hq : NoSessionEffect tr m) :
    ∀ j, tr.length ≤ j → ((m.next tr).at? j : Option TRStEntry) = none := fun j hj => by
  by_cases hj' : j < (m.next tr).length
  · exact (hq j (by simp only [newIndices, List.mem_range'_1]; omega)).1
  · simp only [Trace.at?, hj', ↓reduceDIte]

theorem bksF_le_runMoves (tr : ExecTrace) (δ : List Move) : tr ≤ (runMoves δ tr).1 :=
  DY.Libsignal.Composed.Refinement.runMoves_le δ tr

theorem newBobSinfo_of_noSessionEffect {bob : Participant} {tr : ExecTrace} {m : Move}
    (hq : NoSessionEffect tr m) : NewBobSinfo bob tr (m.next tr) :=
  newBobSinfo_of_noNewSt (bksF_noNewSt_of_noSessionEffect hq)

private theorem bksF_noNewSt_of_movesFrom : ∀ (tr : ExecTrace) (δ : List Move),
      MovesFrom (fun tr m => NoSessionEffect tr m) tr δ →
      ∀ j, tr.length ≤ j → (((runMoves δ tr).1).at? j : Option TRStEntry) = none
  | tr, [], _ => fun j hj => by simp only [runMoves, Trace.at?, show ¬ j < tr.length by omega, ↓reduceDIte]
  | tr, m :: δ, ⟨hm, hδ⟩ => fun j hj => by
    simp only [runMoves]
    by_cases hlt : j < (m.next tr).length
    · rw [bks_at?_of_le (bksF_le_runMoves (m.next tr) δ) hlt]
      exact bksF_noNewSt_of_noSessionEffect hm j hj
    · exact bksF_noNewSt_of_movesFrom (m.next tr) δ hδ j (Nat.le_of_not_lt hlt)

theorem newBobSinfo_of_movesFrom_noSessionEffect {bob : Participant} {tr : ExecTrace}
    {δ : List Move} (hq : MovesFrom (fun tr m => NoSessionEffect tr m) tr δ) :
    NewBobSinfo bob tr (runMoves δ tr).1 :=
  newBobSinfo_of_noNewSt (bksF_noNewSt_of_movesFrom tr δ hq)

/-- Transports `BobRecordBaseKeyInSession` from `ms₀` to `ms₀ ++ δ` when every new Bob snapshot
continues a current one and Bob's post-block record preserves `current.aliceBaseKey`. -/
theorem bks_of_ext {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms₀ δ : List Move}
    {records records' : Participant → Option HwBytes}
    (hnew : NewBobSinfo r.bob (runTraceMoves r ms₀) (runTraceMoves r (ms₀ ++ δ)))
    (hrec : ∀ rr', records' r.bob = some (recordBytes rr') →
      ∃ rr, records r.bob = some (recordBytes rr) ∧ rr'.current.aliceBaseKey = rr.current.aliceBaseKey)
    (h : BobRecordBaseKeyInSession interpretation r S g ms₀ records) :
    BobRecordBaseKeyInSession interpretation r S g (ms₀ ++ δ) records' := fun rr' hrr' => by
  obtain ⟨rr, hrr, heq⟩ := hrec rr' hrr'
  show BobBaseKeyOn interpretation S g r.bob (runTraceMoves r (ms₀ ++ δ)) rr'.current.aliceBaseKey
  rw [heq]; exact bobBaseKeyOn_ext (runTrace_le_append r ms₀ δ) hnew (h rr hrr)

theorem bks_rec_of_eq {r : ProtocolSetup} {records records' : Participant → Option HwBytes}
    (h : records' r.bob = records r.bob) :
    ∀ rr', records' r.bob = some (recordBytes rr') → ∃ rr, records r.bob = some (recordBytes rr) ∧
        rr'.current.aliceBaseKey = rr.current.aliceBaseKey :=
  fun rr' hrr' => ⟨rr', h ▸ hrr', rfl⟩

/-- Preserves `BobRecordBaseKeyInSession` across a `NoSessionEffect` block that leaves Bob's
record unchanged. -/
theorem bks_frame {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms₀ δ : List Move}
    {records records' : Participant → Option HwBytes}
    (hq : MovesFrom (fun tr m => NoSessionEffect tr m) (runTraceMoves r ms₀) δ)
    (hrec : records' r.bob = records r.bob) (h : BobRecordBaseKeyInSession interpretation r S g ms₀ records) :
    BobRecordBaseKeyInSession interpretation r S g (ms₀ ++ δ) records' :=
  bks_of_ext (by rw [runTrace_append]; exact newBobSinfo_of_movesFrom_noSessionEffect hq)
    (bks_rec_of_eq hrec) h

end Symbolic.Swarm.CREF
