/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.ByteChainReselect.C16 -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Monad
import DY.ALaCarte.Basic
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import Symbolic.Proofs.DyWP.MoveEntryWP
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# Trace-Level Preservation of Receiver Ratchet-Key History

Introduces `TraceStatesP` and the monadic invariant combinator `TracefulP`, equates `RecvHistInvTR`
with `TraceStatesP` over `runTraceMoves`, and proves preservation across `Move.encrypt` and
generic composed moves via `MoveEntryWP`.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.TR.RecvHistStep2

open Symbolic.Swarm.CREF.TR.G1 (RecvHistInvTR)
open Symbolic.Proofs.DyWP.MoveEntryWP (EntrySpec MoveHooks TracefulAt)

cref_open
open DY.Libsignal.TripleRatchet (TRState)
open DY.Libsignal.PQXDH (PQXDHEvent)
open CryptoProofLib.Refinement (ExternInterpretation)

abbrev StEntry :=
  PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)

/-! ## `TraceStatesP` and `TracefulP` -/

/-- A trace entry whose stored `TRState` (if it is a `StEntry`) satisfies `P`. -/
@[expose] def EntryStatesP (P : TRState → Prop) (ent : ExecTrace.Entry) : Prop :=
  ∀ e : StEntry, TraceEntryHas.proj ent = some e → P e.st.state

/-- Every stored `TRState` entry on `tr` satisfies `P`. -/
@[expose] def TraceStatesP (P : TRState → Prop) (tr : ExecTrace) : Prop :=
  ∀ j (hj : j < tr.length), EntryStatesP P (tr.at j hj)

theorem traceStatesP_append {P : TRState → Prop} {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E} (hent : EntryStatesP P (TraceEntryHas.inj e))
    (htr : TraceStatesP P tr) : TraceStatesP P (tr.append e) := by
  intro j hj
  by_cases hlt : j < tr.length
  · rw [← DY.Trace.at_le tr (tr.append e) j hlt (DY.Trace.append_le tr e)]
    exact htr j hlt
  · have heq : j = tr.length := by
      simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hj; omega
    subst heq
    simpa [DY.Trace.append_eq_1, DY.Trace.snoc, DY.Trace.at_eq_2,
      DY.Trace.length_eq_1, DY.Trace.length_eq_2] using hent

theorem traceStatesP_at?_st {P : TRState → Prop} {tr : ExecTrace} (htr : TraceStatesP P tr)
    {j : Nat} {e : StEntry} (h : (tr.at? j : Option StEntry) = some e) : P e.st.state := by
  unfold DY.Trace.at? at h
  split at h
  · next hj => exact htr j hj e h
  · cases h

theorem traceStatesP_of_at? {P : TRState → Prop} {tr : ExecTrace}
    (h : ∀ j (e : StEntry), (tr.at? j : Option StEntry) = some e → P e.st.state) :
    TraceStatesP P tr := fun j hj e he =>
  h j e (by simp only [DY.Trace.at?, hj, ↓reduceDIte]; exact he)

/-- Monad combinator: running `x` from a `TraceStatesP P` trace preserves `TraceStatesP P` and
establishes `Q` on any returned value. -/
@[expose] def TracefulP (P : TRState → Prop) {α : Type} (Q : α → Prop) (x : Traceful α) : Prop :=
  ∀ tr : ExecTrace, TraceStatesP P tr →
    TraceStatesP P (x.run tr).2.val ∧ ∀ a, (x.run tr).1 = some a → Q a

theorem run_bind_fst {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).1 = match (x.run tr).1 with
      | some a => ((f a).run (x.run tr).2.val).1 | none => none :=
  Symbolic.Swarm.COMPOSED.CompTrace.run_bind_fst x f tr

theorem run_bind_snd {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).2.val = match (x.run tr).1 with
      | some a => ((f a).run (x.run tr).2.val).2.val | none => (x.run tr).2.val :=
  Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd x f tr

theorem TracefulP.pure {P : TRState → Prop} {α : Type} {Q : α → Prop} {a : α} (ha : Q a) :
    TracefulP P Q (Pure.pure a) := fun tr htr => by
  simp only [DY.Traceful.run_eq_1]
  exact ⟨htr, fun _ hb => by cases hb; exact ha⟩

theorem TracefulP.bind {P : TRState → Prop} {α β : Type} {Q₁ : α → Prop} {Q₂ : β → Prop}
    {x : Traceful α} {f : α → Traceful β} (hx : TracefulP P Q₁ x)
    (hf : ∀ a, Q₁ a → TracefulP P Q₂ (f a)) : TracefulP P Q₂ (x >>= f) := by
  intro tr htr
  rw [run_bind_snd, run_bind_fst]
  have h1 := hx tr htr
  cases hres : (x.run tr).1 with
  | none => exact ⟨h1.1, fun _ hb => by cases hb⟩
  | some a => exact hf a (h1.2 a hres) (x.run tr).2.val h1.1

theorem tracefulP_run_snd {P : TRState → Prop} {α : Type} {Q : α → Prop} {x : Traceful α}
    (hx : TracefulP P Q x) {tr : ExecTrace} (htr : TraceStatesP P tr) :
    TraceStatesP P ((x >>= fun _ => Pure.pure ()).run tr).2.val :=
  (TracefulP.bind hx (fun _ _ => TracefulP.pure (Q := fun _ => True) trivial) tr htr).1

private def statesPSpec (P : TRState → Prop) : EntrySpec where
  Bound _ := True
  PTR _ _ _ st := P st
  PPQ _ _ _ _ := True
  PEv _ _ _ := True
  bound_le _ h := h
  ptr_mono {_ _} _ {_ _ _} h := h
  ppq_mono {_ _} _ {_ _ _} h := h
  pev_mono {_ _} _ {_ _} h := h

private theorem tracefulP_of_at {P : TRState → Prop} {α : Type} {Q : ExecTrace → ExecTrace → α → Prop}
    {x : Traceful α} (h : ∀ tr, TracefulAt (statesPSpec P) tr (Q tr) x) :
    TracefulP P (fun _ => True) x := fun tr htr => by
  have hres := h tr (fun j hj => ⟨htr j hj, fun _ _ => trivial, fun _ _ => trivial⟩) trivial
  exact ⟨fun j hj => (hres.1 j hj).1, fun _ _ => trivial⟩

theorem TracefulP.receiveMessage {P : TRState → Prop} (j : Nat) :
    TracefulP P (fun _ => True) (Network.receiveMessage j) :=
  tracefulP_of_at fun _ => TracefulAt.receiveMessage j

theorem TracefulP.logEventPQ {P : TRState → Prop} (ev : PQXDHEvent) :
    TracefulP P (fun _ => True) (DY.ProtocolEvent.logEvent ev) :=
  tracefulP_of_at fun _ => TracefulAt.logEvent_pq ev (fun _ => trivial)

theorem TracefulP.requireTracePredicate {P : TRState → Prop} (p : ExecTrace → Bool) :
    TracefulP P (fun _ => True) (PQXDH.guardTrace p) := fun tr htr => by
  unfold PQXDH.guardTrace; simp only [Traceful.run_mk]
  split <;> exact ⟨htr, fun _ _ => trivial⟩

theorem traceStatesP_setupTrace {P : TRState → Prop} (r₀ : ProtocolSetup) :
    TraceStatesP P (setupTrace r₀) := by
  have hact : TracefulP P (fun _ => True) (setupAct r₀.alice r₀.bob r₀.withOpk) :=
    tracefulP_of_at fun _ => TracefulAt.setupAct_of (S := statesPSpec P)
      (fun _ p => TracefulAt.registerIdentity_of p (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (fun _ b j => TracefulAt.genSignedPrekey_of b j (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (fun _ b j => TracefulAt.genPQPrekey_of b j (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (fun _ b => TracefulAt.genOneTimePrekey_of b (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      r₀.alice r₀.bob r₀.withOpk
  exact (hact Trace.nil (fun j hj => absurd hj (DY.Trace.nil_length_not_lt j))).1

/-! ## `availableStates` Equivalence and Preservation -/

/-- `P` depends only on the receiver chains `recv`. -/
@[expose] def RecvDetermined (P : TRState → Prop) : Prop :=
  ∀ st st' : TRState, st'.recv = st.recv → P st → P st'

theorem le_runMoves_fst : ∀ (ms : List Move) (tr : ExecTrace), tr ≤ (runMoves ms tr).1
  | [], tr => Trace.le_refl tr
  | m :: ms, tr =>
    Trace.le_trans tr (m.next tr) (runMoves ms (m.next tr)).1
      (m.act.run tr).2.property (le_runMoves_fst ms (m.next tr))

/-- A stored snapshot of the run trace is an available state (`setupTrace r₀` stores no
`TRState`). -/
theorem mem_availableStates_of_at? (r₀ : ProtocolSetup) (ms : List Move) {j : Nat} {e : StEntry}
    (he : ((runTraceMoves r₀ ms).at? j : Option StEntry) = some e) :
    e.st.state ∈ availableStates r₀ (runTraceMoves r₀ ms) := by
  have hlt : j < (runTraceMoves r₀ ms).length := by
    have := Trace.at?_eq_some_implies_length_le (EntryT := StEntry) (runTraceMoves r₀ ms) j
    rwa [he] at this
  have hge : (setupTrace r₀).length ≤ j := by
    by_contra hlt0
    have hlt0' := Nat.lt_of_not_ge hlt0
    have hat0 : ((setupTrace r₀).at? j : Option StEntry) = some e := by
      simp only [Trace.at?, hlt0', hlt, ↓reduceDIte] at he ⊢
      rwa [Trace.at_le (setupTrace r₀) (runTraceMoves r₀ ms) j hlt0' (le_runMoves_fst ms _)]
    exact traceStatesP_at?_st (traceStatesP_setupTrace (P := fun _ => False) r₀) hat0
  unfold availableStates storedStates DY.Libsignal.Composed.Refinement.newIndices
    DY.ExecTrace.getLocalStateAt
  rw [List.mem_map]
  refine ⟨e.st, List.mem_filterMap.mpr
    ⟨j, List.mem_range'.mpr ⟨j - (setupTrace r₀).length, by omega, by omega⟩, by rw [he]; rfl⟩,
    rfl⟩

theorem traceStatesP_runTrace_of_forall {P : TRState → Prop} (r₀ : ProtocolSetup) (ms : List Move)
    (h : ∀ st ∈ availableStates r₀ (runTraceMoves r₀ ms), P st) :
    TraceStatesP P (runTraceMoves r₀ ms) :=
  traceStatesP_of_at? fun _ _ he => h _ (mem_availableStates_of_at? r₀ ms he)

theorem forall_availableStates_of_traceStatesP {P : TRState → Prop} (r₀ : ProtocolSetup)
    {tr : ExecTrace} (htr : TraceStatesP P tr) :
    ∀ st ∈ availableStates r₀ tr, P st := by
  intro st hst
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hst
  unfold storedStates DY.Libsignal.Composed.Refinement.newIndices DY.ExecTrace.getLocalStateAt at hls
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hls
  cases he : (tr.at? i : Option StEntry) with
  | none => rw [he] at hi; cases hi
  | some e =>
    rw [he] at hi; injection hi with hi; subst hi
    exact traceStatesP_at?_st htr he

theorem traceStatesP_encrypt_next {P : TRState → Prop} (hP : RecvDetermined P)
    (me : Participant) (stateIdx coinsLen pqIdx : Nat) (wrap : Option (Nat × Nat) := none)
    {tr : ExecTrace} (htr : TraceStatesP P tr) :
    TraceStatesP P ((Move.encrypt me stateIdx coinsLen pqIdx wrap).next tr) := by
  dsimp only [Move.next, Move.act]
  refine tracefulP_run_snd (tracefulP_of_at (Q := fun _ _ _ => True) fun _ => ?_) htr
  unfold TripleRatchet.messageEncrypt
  exact (TracefulAt.getLocalState_tr me stateIdx).bind fun _ st _ ⟨_, _, hst⟩ =>
    (TracefulAt.guardP _).bind fun _ _ _ _ =>
    (TracefulAt.genRand 32).bind fun _ _ _ _ =>
    (TracefulAt.genRand coinsLen).bind fun _ _ _ _ =>
    (TracefulAt.sendMessage _).bind fun _ _ _ _ =>
    (TracefulAt.receiveMessage pqIdx).bind fun _ _ _ _ =>
    (TracefulAt.logEvent_tr _).bind fun _ _ _ _ =>
    (TracefulAt.logMessageKeyAndStore me _ .sender _ _ _ _ _ _ fun _ _ _ => by
      exact hP st _ rfl hst).bind
      fun _ _ _ _ => (TracefulAt.sendMessage _).mono fun _ _ _ => trivial

/-- `Move.encrypt` preserves `RecvHistInvTR` at the same ghost. -/
theorem recvHistInvTR_encrypt {interpretation : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {r₀ : ProtocolSetup} {ms : List Move} (me : Participant)
    (stateIdx coinsLen pqIdx : Nat) (wrap : Option (Nat × Nat) := none)
    (h : RecvHistInvTR interpretation S g r₀ ms) :
    RecvHistInvTR interpretation S g r₀ (ms ++ [Move.encrypt me stateIdx coinsLen pqIdx wrap]) := by
  unfold RecvHistInvTR; rw [runTrace_snoc]
  exact forall_availableStates_of_traceStatesP r₀
    (traceStatesP_encrypt_next (fun _ _ heq hnd => heq ▸ hnd) me stateIdx coinsLen pqIdx wrap
      (traceStatesP_runTrace_of_forall r₀ ms h))

/-! ## Generic `TraceStatesP` Preservation Across All Composed Moves -/

/-- Generic `Move.next` preservation of `TraceStatesP P` from the 6 state-producing transitions. -/
theorem traceStatesP_move_next {P : TRState → Prop}
    (hAlice : ∀ (b : Participant) (myIk peerIk dhsA spk rk ck pqr : DY.Bytes),
      (∃ s m, pqr = DY.KdfExtract.kdfExtract s m) →
      P (TripleRatchet.initAliceState b myIk peerIk dhsA spk rk ck pqr))
    (hBob : ∀ (a : Participant) (myIk peerIk spkSk ratchetKey rk ck pqr rk1 dhs : DY.Bytes)
      (c c' : TripleRatchet.RecvChain) (pqMsg : DY.Bytes) (spqrMsgIdx : UInt32)
      (spqr' key : DY.Bytes),
      let st0 := TripleRatchet.initBobState a myIk peerIk spkSk ratchetKey rk ck pqr
      TripleRatchet.recvHalfStep st0.toDRState ratchetKey = some (rk1, c) →
      let st1 : TRState := { st0 with
        rk := (TripleRatchet.createChain rk1 ratchetKey dhs).1, dhs := dhs,
        cks := (TripleRatchet.createChain rk1 ratchetKey dhs).2, ns := 0, pn := 0, rIdx := 2,
        recv := TripleRatchet.pushRecvChain [] c }
      DY.Spqr.spqrRecv st1.spqr pqMsg spqrMsgIdx = some (spqr', key) →
      P { st1 with recv := TripleRatchet.setRecvChain st1.recv c', spqr := spqr' })
    (hEncrypt : ∀ (st : TRState) (coins : DY.Bytes), P st → P { st with
        cks := (TripleRatchet.kdfCk st.cks).1, ns := st.ns + 1,
        spqr := (DY.Spqr.spqrSend st.spqr coins).1 })
    (hDhStep : ∀ (st : TRState) (pk rk1 dhs : DY.Bytes) (c : TripleRatchet.RecvChain),
      P st → TripleRatchet.findRecvChain st.recv pk = none →
      TripleRatchet.recvHalfStep st.toDRState pk = some (rk1, c) →
      P { st with
        rk := (TripleRatchet.createChain rk1 pk dhs).1, dhs := dhs,
        cks := (TripleRatchet.createChain rk1 pk dhs).2, ns := 0,
        pn := if st.ns = 0 then 0 else st.ns - 1,
        rIdx := st.rIdx + 2, recv := TripleRatchet.pushRecvChain st.recv c })
    (hDecryptCommit : ∀ (st : TRState) (c' : TripleRatchet.RecvChain) (pqMsg : DY.Bytes)
      (spqrMsgIdx : UInt32) (spqr' key : DY.Bytes), P st →
      DY.Spqr.spqrRecv st.spqr pqMsg spqrMsgIdx = some (spqr', key) →
      P { st with recv := TripleRatchet.setRecvChain st.recv c', spqr := spqr' })
    (hDecryptSkipped : ∀ (st : TRState) (pqMsg : DY.Bytes) (spqrMsgIdx : UInt32)
      (spqr' key : DY.Bytes), P st →
      DY.Spqr.spqrRecv st.spqr pqMsg spqrMsgIdx = some (spqr', key) →
      P { st with spqr := spqr' })
    (m : Move) (tr : ExecTrace) (htr : TraceStatesP P tr) :
    TraceStatesP P (m.next tr) := by
  have hooks : MoveHooks (statesPSpec P) :=
    { nonReg := fun _ _ _ _ => trivial
      aliceStart := fun _ a b idStateIdx regIdxB bh =>
        TracefulAt.aliceStart_of (fun _ _ _ _ => trivial) a b idStateIdx regIdxB bh
          fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hag _ _ _ _ _ => by
            refine hAlice b _ _ _ _ _ _ _ ?_
            unfold DY.Libsignal.PQXDH.aliceAgreement at hag
            simp only [Prod.mk.injEq] at hag
            rw [← hag.2]; exact ⟨_, _, rfl⟩
      bobStart := fun _ b a kh regIdxA mh pqIdx spqrMsgIdx =>
        TracefulAt.bobStart_of (fun _ _ _ _ => trivial) b a kh regIdxA mh pqIdx spqrMsgIdx
          fun _ _ _ _ _ _ msg rk1 c c' _ spqr' key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              hhalf _ hspqr _ _ _ _ =>
            hBob a _ _ _ _ _ _ _ rk1 _ c c' msg.pqRatchet spqrMsgIdx spqr' key hhalf hspqr
      encrypt := fun _ _ _ _ st coins _ hst _ _ => hEncrypt st coins hst
      noRatchet := fun _ _ _ _ st msg _ c' _ spqr' key spqrMsgIdx _ hst _ _ _ _ hspqr _ =>
        hDecryptCommit st c' msg.pqRatchet spqrMsgIdx spqr' key hst hspqr
      ratchet := fun _ _ _ _ st msg rk1 c c' _ spqr' key spqrMsgIdx _ hst _ _ hfind hhalf _
          hspqr _ =>
        hDecryptCommit _ c' msg.pqRatchet spqrMsgIdx spqr' key
          (hDhStep st msg.ratchetKey rk1 _ c hst hfind hhalf) hspqr
      decryptSkipped := fun _ _ _ _ st pqMsg spqrMsgIdx spqr' key _ hst _ hspqr _ =>
        hDecryptSkipped st pqMsg spqrMsgIdx spqr' key hst hspqr }
  have hres := hooks.move_next (m := m) (fun _ a b withOpk =>
    TracefulAt.setupAct_of (S := statesPSpec P)
      (fun _ p => TracefulAt.registerIdentity_of p (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (fun _ b j => TracefulAt.genSignedPrekey_of b j (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (fun _ b j => TracefulAt.genPQPrekey_of b j (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      (fun _ b => TracefulAt.genOneTimePrekey_of b (fun _ _ _ => trivial) (fun _ _ _ => trivial))
      a b withOpk) (fun j hj => ⟨htr j hj, fun _ _ => trivial, fun _ _ => trivial⟩) trivial
  exact fun j hj => (hres j hj).1

private theorem traceStatesP_runMoves_aux {P : TRState → Prop}
    (hstep : ∀ (m : Move) (tr : ExecTrace), TraceStatesP P tr → TraceStatesP P (m.next tr)) :
    ∀ (ms : List Move) (tr : ExecTrace), TraceStatesP P tr → TraceStatesP P (runMoves ms tr).1
  | [], _, htr => htr
  | m :: ms, tr, htr => traceStatesP_runMoves_aux hstep ms (m.next tr) (hstep m tr htr)

theorem traceStatesP_runTraceMoves {P : TRState → Prop}
    (hstep : ∀ (m : Move) (tr : ExecTrace), TraceStatesP P tr → TraceStatesP P (m.next tr))
    (r₀ : ProtocolSetup) (ms : List Move) : TraceStatesP P (runTraceMoves r₀ ms) :=
  traceStatesP_runMoves_aux hstep ms (setupTrace r₀) (traceStatesP_setupTrace (P := P) r₀)

theorem traceStatesP_of_getLocalState {P : TRState → Prop} {r₀ : ProtocolSetup} {ms : List Move}
    {p : Participant} {stateIdx : Nat} {st : TRState} (htr : TraceStatesP P (runTraceMoves r₀ ms))
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st) : P st :=
  ((TracefulAt.getLocalState_tr (S := statesPSpec P) p stateIdx
    (fun j hj => ⟨htr j hj, fun _ _ => trivial, fun _ _ => trivial⟩) trivial).2 st hst).2.2

end Symbolic.Swarm.CREF.TR.RecvHistStep2
