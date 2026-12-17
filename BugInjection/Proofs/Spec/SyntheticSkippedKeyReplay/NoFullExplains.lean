/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Defs
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PeelAgreeKit

/-!
# Unconditional `¬ Explains` Proof for `synthetic-skipped-key-replay`
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent CliEvent RunEvent)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open Symbolic.Swarm.COMPOSED
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PeelAgreeKit
  (step_invisible_eq_network runSteps_network_preserves)

@[expose] public section

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-! ## Symbolic Trace Execution & Invariant Lemmas for `not_explains_trace` -/

theorem p_c1_message_tryFrom_counter_zero :
    ∃ m, CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec p_c1.message = .ok m ∧
      m.counter = 0 := by
  have h : (match CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec p_c1.message with
    | .ok m => decide (m.counter = 0)
    | .error _ => false) = true := by decide +kernel
  cases htry : CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec p_c1.message with
  | error _ => rw [htry] at h; cases h
  | ok m => rw [htry] at h; exact ⟨m, rfl, of_decide_eq_true h⟩

theorem runWrapped_ev4 : runWrapped ev4 = true := by
  show (ev4.input.head? != some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag) = true
  rw [ev4_input_eq_fast]; decide +kernel

theorem runWrapped_ev5 : runWrapped ev5 = true := by
  show (ev5.input.head? != some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag) = true
  rw [← ev4_input_eq_ev5_input, ev4_input_eq_fast]; decide +kernel

theorem runWrapped_ev3 : runWrapped ev3 = true := by
  show (ev3.input.head? != some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag) = true
  rw [ev3_input_eq_fast]; decide +kernel

theorem run_bind_isSome {α β : Type} {x : Traceful α} {f : α → Traceful β} {tr : ExecTrace}
    (h : ((x >>= f).run tr).1.isSome = true) :
    ∃ a, (x.run tr).1 = some a ∧
      ((f a).run (x.run tr).2.val).1.isSome = true ∧
      ((x >>= f).run tr).2.val = ((f a).run (x.run tr).2.val).2.val := by
  rw [CompTrace.run_bind_fst] at h
  rcases hx : (x.run tr).1 with _ | a
  · rw [hx] at h; cases h
  · exact ⟨a, rfl, by rwa [hx] at h, by rw [CompTrace.run_bind_snd, hx]⟩

theorem sendMessage_run (t : DY.Bytes) (tr : ExecTrace) :
    ((DY.Network.sendMessage t : Traceful Nat).run tr).1 = some tr.length ∧
    ((DY.Network.sendMessage t : Traceful Nat).run tr).2.val = tr.append (CompTrace.NetE t) := by
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1]
  rw [Traceful.run_mk]; exact ⟨rfl, rfl⟩

theorem genRand_run (n : Nat) (tr : ExecTrace) :
    ((DY.Random.genRand n : Traceful DY.Bytes).run tr).1 = some (CompTrace.mkRand tr.length n) ∧
    ((DY.Random.genRand n : Traceful DY.Bytes).run tr).2.val = tr.append (CompTrace.RndE n) := by
  simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1]
  rw [CompTrace.run_bind_fst, CompTrace.run_bind_snd, Traceful.run_mk]
  dsimp only; rw [Traceful.run_pure]; exact ⟨rfl, rfl⟩

private theorem logEvent_run {Ev : Type} [DY.ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    (ev : Ev) (tr : ExecTrace) :
    ((DY.ProtocolEvent.logEvent ev : Traceful Unit).run tr).1 = some () ∧
    ((DY.ProtocolEvent.logEvent ev : Traceful Unit).run tr).2.val =
      tr.append (DY.ProtocolEvent.ExecEntryT.mk ev) := by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1]
  rw [CompTrace.run_bind_fst, CompTrace.run_bind_snd, Traceful.run_mk]
  dsimp only; rw [Traceful.run_pure]; exact ⟨rfl, rfl⟩

theorem logEvent_tr_run (ev : DY.Libsignal.TripleRatchet.TREvent) (tr : ExecTrace) :
    ((DY.ProtocolEvent.logEvent ev : Traceful Unit).run tr).1 = some () ∧
    ((DY.ProtocolEvent.logEvent ev : Traceful Unit).run tr).2.val =
      tr.append (CompTrace.TREvE ev) :=
  logEvent_run ev tr

theorem logEvent_pq_run (ev : DY.Libsignal.PQXDH.PQXDHEvent) (tr : ExecTrace) :
    ((DY.ProtocolEvent.logEvent ev : Traceful Unit).run tr).1 = some () ∧
    ((DY.ProtocolEvent.logEvent ev : Traceful Unit).run tr).2.val =
      tr.append (CompTrace.PQEvE ev) :=
  logEvent_run ev tr

theorem logEvent_c_run (ev : ComposedEvent) (tr : ExecTrace) :
    ((DY.ProtocolEvent.logEvent ev : Traceful Unit).run tr).1 = some () ∧
    ((DY.ProtocolEvent.logEvent ev : Traceful Unit).run tr).2.val =
      tr.append (CompTrace.CEvE ev) :=
  logEvent_run ev tr

theorem storeLocalState_tr_run (me : Participant) (st : DY.Libsignal.TripleRatchet.TRState)
    (tr : ExecTrace) :
    ((DY.PersistentLocalState.storeLocalState me st : Traceful Nat).run tr).1 = some tr.length ∧
    ((DY.PersistentLocalState.storeLocalState me st : Traceful Nat).run tr).2.val =
      tr.append (CompTrace.TRStE me st) := by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1]
  rw [Traceful.run_mk]; exact ⟨rfl, rfl⟩

private theorem storeLocalState_pq_run (me : Participant) (st : DY.Libsignal.PQXDH.PQXDHState)
    (tr : ExecTrace) :
    ((DY.PersistentLocalState.storeLocalState me st : Traceful Nat).run tr).1 = some tr.length ∧
    ((DY.PersistentLocalState.storeLocalState me st : Traceful Nat).run tr).2.val =
      tr.append (CompTrace.PQStE me st) := by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1]
  rw [Traceful.run_mk]; exact ⟨rfl, rfl⟩

def NoBobBefore3 (tr : ExecTrace) : Prop :=
  (∀ idx st, ¬ CompTrace.TRStateStoredAt "bob" st idx tr) ∧
  (∀ idx s pk n seed rIdx src,
    ¬ tr.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored s pk n seed rIdx src) idx) ∧
  (∀ idx b a ikB ikA spk pqpk opk ek ct keys,
    ¬ tr.EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) idx)

private theorem noBobBefore3_append_other {E : Type} [DY.ExecTraceTypes.Has E]
    {tr : ExecTrace} (e : E)
    (h1 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option CompTrace.TRStEntry) = none)
    (h2 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option CompTrace.TREntry) = none)
    (h3 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option CompTrace.PQXDHEntry) = none)
    (h : NoBobBefore3 tr) : NoBobBefore3 (tr.append e) :=
  ⟨fun i st hs => h.1 i st (CompTrace.trStateStoredAt_append_other h1 hs),
   fun i _ _ _ _ _ _ he => h.2.1 i _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other h2 he),
   fun i _ _ _ _ _ _ _ _ _ _ he => h.2.2 i _ _ _ _ _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other h3 he)⟩

theorem noBobBefore3_append_net {tr : ExecTrace} (t : DY.Bytes) (h : NoBobBefore3 tr) :
    NoBobBefore3 (tr.append (CompTrace.NetE t)) :=
  noBobBefore3_append_other (CompTrace.NetE t) rfl rfl rfl h

theorem noBobBefore3_append_rnd {tr : ExecTrace} (n : Nat) (h : NoBobBefore3 tr) :
    NoBobBefore3 (tr.append (CompTrace.RndE n)) :=
  noBobBefore3_append_other (CompTrace.RndE n) rfl rfl rfl h

theorem noBobBefore3_append_pqEv {tr : ExecTrace}
    (ev : DY.Libsignal.PQXDH.PQXDHEvent)
    (hnot : ∀ b a ikB ikA spk pqpk opk ek ct keys,
      ev ≠ DY.Libsignal.PQXDH.PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys)
    (h : NoBobBefore3 tr) : NoBobBefore3 (tr.append (CompTrace.PQEvE ev)) :=
  ⟨fun i st hs => h.1 i st (CompTrace.trStateStoredAt_append_other rfl hs),
   fun i _ _ _ _ _ _ he => h.2.1 i _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other rfl he),
   fun i b a ikB ikA spk pqpk opk ek ct keys he =>
     (CompTrace.eventLoggedAt_append_same he).elim
       (fun h' => h.2.2 i b a ikB ikA spk pqpk opk ek ct keys h'.2)
       (fun h' => hnot b a ikB ikA spk pqpk opk ek ct keys h'.2)⟩

private theorem preserves_nb_trSt (st : DY.Libsignal.TripleRatchet.TRState) :
    CompTrace.Preserves NoBobBefore3 (DY.PersistentLocalState.storeLocalState "alice" st) :=
  fun tr h => (storeLocalState_tr_run "alice" st tr).2.symm ▸
    ⟨fun i st' hs => (CompTrace.trStateStoredAt_append_same hs).elim
       (fun h' => h.1 i st' h'.2) (fun h' => absurd h'.2.1 (by decide)),
     fun i _ _ _ _ _ _ he => h.2.1 i _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other rfl he),
     fun i _ _ _ _ _ _ _ _ _ _ he => h.2.2 i _ _ _ _ _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other rfl he)⟩

private theorem preserves_nb_logTr (ev : DY.Libsignal.TripleRatchet.TREvent)
    (hnot : ∀ s pk n seed rIdx src,
      ev ≠ DY.Libsignal.TripleRatchet.TREvent.SkippedKeyStored s pk n seed rIdx src) :
    CompTrace.Preserves NoBobBefore3 (DY.ProtocolEvent.logEvent ev) :=
  fun tr h => (logEvent_tr_run ev tr).2.symm ▸
    ⟨fun i st hs => h.1 i st (CompTrace.trStateStoredAt_append_other rfl hs),
     fun i s pk n seed rIdx src he => (CompTrace.eventLoggedAt_append_same he).elim
       (fun h' => h.2.1 i s pk n seed rIdx src h'.2) (fun h' => hnot s pk n seed rIdx src h'.2),
     fun i _ _ _ _ _ _ _ _ _ _ he => h.2.2 i _ _ _ _ _ _ _ _ _ _ (CompTrace.eventLoggedAt_append_other rfl he)⟩

private theorem preserves_nb_logPq (ev : DY.Libsignal.PQXDH.PQXDHEvent)
    (hnot : ∀ a b ikA ikB spk pqpk opk ek ct keys,
      ev ≠ DY.Libsignal.PQXDH.PQXDHEvent.BobDone a b ikA ikB spk pqpk opk ek ct keys) :
    CompTrace.Preserves NoBobBefore3 (DY.ProtocolEvent.logEvent ev) :=
  fun tr h => (logEvent_pq_run ev tr).2.symm ▸ noBobBefore3_append_pqEv ev hnot h

private theorem preserves_nb_storePq (p : Participant) (st : DY.Libsignal.PQXDH.PQXDHState) :
    CompTrace.Preserves NoBobBefore3 (DY.PersistentLocalState.storeLocalState p st) :=
  fun tr h => (storeLocalState_pq_run p st tr).2.symm ▸
    noBobBefore3_append_other (CompTrace.PQStE p st) rfl rfl rfl h

local macro "noBob_tac" : tactic => `(tactic| repeat (first
  | with_reducible apply CompTrace.Preserves.bind | with_reducible apply CompTrace.Preserves.pure
  | with_reducible apply CompTrace.Preserves.failure
  | with_reducible apply CompTrace.Preserves.requireTracePredicate
  | with_reducible apply CompTrace.Preserves.getLocalState_tr
  | with_reducible apply CompTrace.Preserves.getLocalState_pq
  | with_reducible apply CompTrace.Preserves.receiveMessage
  | with_reducible apply CompTrace.Preserves.guardP | with_reducible apply CompTrace.Preserves.traceLength
  | exact fun tr h => (genRand_run _ tr).2.symm ▸ noBobBefore3_append_rnd _ h
  | exact fun tr h => (sendMessage_run _ tr).2.symm ▸ noBobBefore3_append_net _ h
  | exact fun tr h => (logEvent_c_run _ tr).2.symm ▸ noBobBefore3_append_other (CompTrace.CEvE _) rfl rfl rfl h
  | with_reducible apply preserves_nb_storePq | with_reducible apply preserves_nb_trSt
  | (apply preserves_nb_logPq; intros; rintro ⟨⟩)
  | (apply preserves_nb_logTr; intros; rintro ⟨⟩)
  | split | with_reducible intro))

theorem preserves_aliceStart (idIdx regIdxB : Nat) (bh : DY.Libsignal.PQXDH.BundleHandles) :
    CompTrace.Preserves NoBobBefore3 (aliceStart "alice" "bob" idIdx regIdxB bh) := fun tr hInv => by
  unfold aliceStart
  exact CompTrace.bind_aliceHandshake_at "alice" "bob" idIdx regIdxB bh tr hInv
    (noBobBefore3_append_rnd 32 hInv)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      (show CompTrace.Preserves NoBobBefore3 _ by noBob_tac) _
        (noBobBefore3_append_rnd 32 (noBobBefore3_append_rnd 32 hInv)))

theorem noBobBefore3_runSteps_invisible {ss : List Step} {tr : ExecTrace}
    (hInv : ∀ x ∈ ss, x.cls = .invisible) (h : NoBobBefore3 tr) :
    NoBobBefore3 (runSteps ss tr) :=
  runSteps_network_preserves (fun m _ hm => noBobBefore3_append_net m hm) ss
    (fun x hx => step_invisible_eq_network (hInv x hx)) h

theorem noBobBefore3_setupTrace (r : ProtocolSetup) : NoBobBefore3 (setupTrace r) := by
  have hnil : NoBobBefore3 Trace.nil :=
    ⟨fun _ _ h => by simp [CompTrace.TRStateStoredAt, Trace.at?, DY.Trace.length_eq_1] at h,
     fun _ _ _ _ _ _ _ h => by rw [DY.Trace.EventLoggedAt_eq_1] at h; simp [Trace.at?, DY.Trace.length_eq_1] at h,
     fun _ _ _ _ _ _ _ _ _ _ _ h => by rw [DY.Trace.EventLoggedAt_eq_1] at h; simp [Trace.at?, DY.Trace.length_eq_1] at h⟩
  unfold setupTrace DY.Libsignal.Composed.Refinement.setupAct
  exact (show CompTrace.Preserves NoBobBefore3 _ by
    unfold DY.Libsignal.PQXDH.registerIdentity DY.Libsignal.PQXDH.genSignedPrekey
      DY.Libsignal.PQXDH.genPQPrekey DY.Libsignal.PQXDH.genOneTimePrekey DY.Libsignal.PQXDH.getKey
    noBob_tac) Trace.nil hnil

theorem noBobBefore3_alice_step {s : Step} {tr : ExecTrace}
    (hstep : (∃ idStateIdx regIdxB h, s = .aliceStart "alice" "bob" idStateIdx regIdxB h) ∨
             (∃ stateIdx coinsLen pqIdx, s = .messageEncrypt "alice" stateIdx coinsLen pqIdx) ∨
             (∃ stateIdx, s = .messageEncryptAbort "alice" stateIdx))
    (h : NoBobBefore3 tr) : NoBobBefore3 (s.next tr) := by
  rcases hstep with ⟨i, j, bh, rfl⟩ | ⟨st, cl, pq, rfl⟩ | ⟨st, rfl⟩
  · rw [show (Step.aliceStart "alice" "bob" i j bh).next tr =
        ((aliceStart "alice" "bob" i j bh).run tr).2.val from
      stepIn_next aliceStart.reachability ("alice", "bob", i, j, bh) tr]
    exact preserves_aliceStart i j bh tr h
  · rw [show (Step.messageEncrypt "alice" st cl pq).next tr =
        ((DY.Libsignal.TripleRatchet.messageEncrypt "alice" st cl pq).run tr).2.val from
      stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability ("alice", st, cl, pq) tr]
    exact (show CompTrace.Preserves NoBobBefore3 _ by
      unfold DY.Libsignal.TripleRatchet.messageEncrypt DY.Libsignal.TripleRatchet.logMessageKeyAndStore
      noBob_tac) tr h
  · rw [show (Step.messageEncryptAbort "alice" st).next tr =
        ((DY.Libsignal.TripleRatchet.messageEncryptAbort "alice" st).run tr).2.val from
      stepIn_next DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability ("alice", st) tr]
    exact (show CompTrace.Preserves NoBobBefore3 _ by
      unfold DY.Libsignal.TripleRatchet.messageEncryptAbort; noBob_tac) tr h

theorem getMessageSentAt_eq_of_at? {tr : ExecTrace} {idx : Nat} {msg : DY.Bytes}
    (h : (tr.at? idx : Option CompTrace.NetEntry) = some ⟨msg⟩) :
    tr.getMessageSentAt idx = some msg := by
  simp only [DY.Trace.getMessageSentAt_eq_1, h]

theorem receiveSignalMsg_some {idx : Nat} {tr : ExecTrace}
    {msg : DY.Libsignal.TripleRatchet.TRSignalMsg}
    (h : ((DY.Libsignal.TripleRatchet.receiveSignalMsg idx).run tr).1 = some msg) :
    ∃ raw, (tr.at? idx : Option CompTrace.NetEntry) = some ⟨raw⟩ ∧
      DY.Libsignal.TripleRatchet.parseTrSignalMsg raw = some msg ∧
      ((DY.Libsignal.TripleRatchet.receiveSignalMsg idx).run tr).2.val = tr := by
  have htr : ((DY.Libsignal.TripleRatchet.receiveSignalMsg idx).run tr).2.val = tr :=
    CompTrace.Preserves.receiveSignalMsg (Inv := fun t => t = tr) idx tr rfl
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg at h
  obtain ⟨raw, hraw, h2, _⟩ := run_bind_isSome (Option.isSome_iff_exists.mpr ⟨msg, h⟩)
  rw [CompTrace.receiveMessage_snd] at h2
  have hat : (tr.at? idx : Option CompTrace.NetEntry) = some ⟨raw⟩ := by
    rw [CompTrace.receiveMessage_fst] at hraw
    rcases he : (tr.at? idx : Option CompTrace.NetEntry) with _ | ⟨m⟩
    · rw [he] at hraw; cases hraw
    · rw [he] at hraw; injection hraw with hraw; subst hraw; rfl
  rcases hp : DY.Libsignal.TripleRatchet.parseTrSignalMsg raw with _ | pm
  · rw [hp, Traceful.run_failure] at h2; cases h2
  · rw [CompTrace.run_bind_fst, hraw, CompTrace.receiveMessage_snd] at h
    dsimp only at h; rw [hp] at h; unfold _root_.guard at h
    by_cases hver : pm.version = DY.Libsignal.TripleRatchet.messageVersion
    · simp only [hver, ↓reduceIte, CompTrace.run_bind_fst, Traceful.run_pure] at h
      injection h with h; subst h; exact ⟨raw, hat, hp, htr⟩
    · simp only [hver, ↓reduceIte, CompTrace.run_bind_fst, Traceful.run_failure] at h; cases h

theorem getLocalState_tr_some {me : Participant} {idx : Nat} {tr : ExecTrace}
    {st : DY.Libsignal.TripleRatchet.TRState}
    (h : ((DY.PersistentLocalState.getLocalState me idx :
      Traceful DY.Libsignal.TripleRatchet.TRState).run tr).1 = some st) :
    CompTrace.TRStateStoredAt me st idx tr := by
  rw [CompTrace.getLocalState_tr_fst] at h
  rcases he : (tr.at? idx : Option CompTrace.TRStEntry) with _ | ⟨⟨p, st'⟩⟩
  · rw [he] at h; cases h
  · rw [he] at h; dsimp only at h
    split at h
    · next hp => subst hp; injection h with h; subst h; exact he
    · cases h

theorem getEntry_trEv_some {idx : Nat} {tr : ExecTrace}
    {e : DY.ProtocolEvent.ExecEntryT DY.Libsignal.TripleRatchet.TREvent}
    (h : ((DY.getEntry idx :
      Traceful (DY.ProtocolEvent.ExecEntryT DY.Libsignal.TripleRatchet.TREvent)).run tr).1 = some e) :
    tr.EventLoggedAt e.ev idx ∧
    ((DY.getEntry idx :
      Traceful (DY.ProtocolEvent.ExecEntryT DY.Libsignal.TripleRatchet.TREvent)).run tr).2.val = tr := by
  simp only [DY.getEntry_eq_1] at h ⊢; rw [Traceful.run_mk] at h ⊢; dsimp only at h ⊢
  refine ⟨?_, rfl⟩; rw [DY.Trace.EventLoggedAt_eq_1]; rcases e with ⟨ev⟩; exact h

theorem guard_some {p : Prop} [Decidable p] {tr : ExecTrace}
    (h : ((_root_.guard p : Traceful Unit).run tr).1.isSome = true) :
    p ∧ ((_root_.guard p : Traceful Unit).run tr).2.val = tr := by
  unfold _root_.guard at h ⊢
  split at h
  · next hp => rw [ite_eq_left_iff.mpr fun hc => absurd hp hc, Traceful.run_pure]; exact ⟨hp, rfl⟩
  · rw [Traceful.run_failure] at h; cases h

theorem guardTrace_tr_some {p : ExecTrace → Bool} {tr : ExecTrace}
    (h : ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).1.isSome = true) :
    p tr = true ∧ ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).2.val = tr := by
  unfold DY.Libsignal.TripleRatchet.guardTrace at h ⊢; rw [Traceful.run_mk] at h ⊢; dsimp only at h ⊢
  split at h
  · next hp => exact ⟨hp, rfl⟩
  · cases h

theorem verifyMacAndDecrypt_some_mac {st : DY.Libsignal.TripleRatchet.TRState}
    {msg : DY.Libsignal.TripleRatchet.TRSignalMsg} {pqSalt seed : DY.Bytes} {tr : ExecTrace}
    (h : ((DY.Libsignal.TripleRatchet.verifyMacAndDecrypt st msg pqSalt seed).run tr).1.isSome = true) :
    msg.mac = DY.Libsignal.TripleRatchet.computeMac
      (DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire := by
  unfold DY.Libsignal.TripleRatchet.verifyMacAndDecrypt at h
  obtain ⟨_, hg, _, _⟩ := run_bind_isSome h
  exact (guard_some (Option.isSome_iff_exists.mpr ⟨_, hg⟩)).1

theorem bobHandshake_trace {b a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles}
    {regIdxA ekIdx ctIdx : Nat} {tr : ExecTrace} :
    ((DY.Libsignal.PQXDH.bobHandshake b a kh regIdxA ekIdx ctIdx).run tr).2.val = tr := by
  have h := CompTrace.bind_bobHandshake_at (Inv := fun t => t = tr) b a kh regIdxA ekIdx ctIdx
    (f := Pure.pure) tr rfl (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by rw [Traceful.run_pure])
  rw [CompTrace.run_bind_snd] at h
  rcases hfst : ((DY.Libsignal.PQXDH.bobHandshake b a kh regIdxA ekIdx ctIdx).run tr).1 with _ | o
  · rwa [hfst] at h
  · rw [hfst] at h; dsimp only at h; rwa [Traceful.run_pure] at h

theorem bobHandshake_ek_at? {b a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles}
    {regIdxA ekIdx ctIdx : Nat} {tr : ExecTrace} {o : DY.Libsignal.PQXDH.BobHandshakeOut}
    (h : ((DY.Libsignal.PQXDH.bobHandshake b a kh regIdxA ekIdx ctIdx).run tr).1 = some o) :
    (tr.at? ekIdx : Option CompTrace.NetEntry) = some ⟨o.ek⟩ ∧
    (tr.at? ctIdx : Option CompTrace.NetEntry) = some ⟨o.ct⟩ := by
  let Inv : ExecTrace → Prop := fun t =>
    t = tr ∨ ∃ ek ct, t = tr.append (CompTrace.NetE (DY.Concat.concat ek ct)) ∧
      (tr.at? ekIdx : Option CompTrace.NetEntry) = some ⟨ek⟩ ∧
      (tr.at? ctIdx : Option CompTrace.NetEntry) = some ⟨ct⟩
  have hInv := CompTrace.bind_bobHandshake_at (Inv := Inv) b a kh regIdxA ekIdx ctIdx
    (f := fun out => DY.Network.sendMessage (DY.Concat.concat out.ek out.ct)) tr (Or.inl rfl)
    (fun _ _ _ _ _ _ ek ct _ _ _ _ _ _ _ hek hct _ _ => by
      rw [(sendMessage_run (DY.Concat.concat ek ct) tr).2]; exact Or.inr ⟨ek, ct, rfl, hek, hct⟩)
  rw [CompTrace.run_bind_snd, h, bobHandshake_trace] at hInv; dsimp only at hInv
  rw [(sendMessage_run _ tr).2] at hInv
  rcases hInv with hlen | ⟨ek, ct, heq, hek, hct⟩
  · have hl := congrArg Trace.length hlen; simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hl
  · have hat : ((tr.append (CompTrace.NetE (DY.Concat.concat o.ek o.ct))).at? tr.length :
        Option CompTrace.NetEntry) = some ⟨DY.Concat.concat ek ct⟩ := by
      rw [heq]; exact CompTrace.at?_append_here tr _
    rw [CompTrace.at?_append_here] at hat
    injection hat with hat; injection hat with hat
    have hv := congrArg (fun x : DY.Bytes => x.view? DY.Concat.Concat.SubF) hat
    simp only [DY.Concat.concat, BytesView.view_pack, Option.some.injEq,
      DY.Concat.Concat.SubF.mk.injEq] at hv
    rw [hv.1, hv.2]; exact ⟨hek, hct⟩

theorem mem_bobDoneBaseKeys_of_loggedAt {tr : ExecTrace}
    {b a : Participant} {ikB ikA spk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    {ek ct : DY.Bytes} {keys : DY.Libsignal.PQXDH.HandshakeKeys} {i : Nat}
    (h : tr.EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i) :
    ek ∈ bobDoneBaseKeys tr := by
  have hat : (tr.at? i : Option CompTrace.PQXDHEntry) = some ⟨.BobDone b a ikB ikA spk pqpk opk ek ct keys⟩ := by
    rwa [DY.Trace.EventLoggedAt_eq_1] at h
  have hi := Trace.at?_eq_some_implies_length_le (EntryT := CompTrace.PQXDHEntry) tr i
  rw [hat] at hi
  refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  simp only [DY.Trace.getEventAt_eq_1, hat]

theorem skippedKeyUsedB_true_of_loggedAt {tr : ExecTrace}
    {s : DY.Libsignal.TripleRatchet.SessionInfo} {skIdx i : Nat}
    (h : tr.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.SkippedKeyUsed s skIdx) i) :
    DY.Libsignal.TripleRatchet.skippedKeyUsedB tr skIdx = true := by
  have hat : (tr.at? i : Option CompTrace.TREntry) = some ⟨.SkippedKeyUsed s skIdx⟩ := by
    rwa [DY.Trace.EventLoggedAt_eq_1] at h
  have hi := Trace.at?_eq_some_implies_length_le (EntryT := CompTrace.TREntry) tr i
  rw [hat] at hi
  refine List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  simp only [DY.Trace.getEventAt_eq_1, hat, beq_self_eq_true]

end
end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
