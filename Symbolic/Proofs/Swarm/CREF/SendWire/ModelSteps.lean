/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.SendWire.Ghosts -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random

/-!
# Trace and `ModelRun` Step Lemmas for `SendWire`

Proves `ExecTrace` step equations, visible-entry projections, and `ModelRun` preservation across
`Move.encryptAbort`, `Move.encryptFail`, and `Move.encrypt` (with or without prekey wrapping).
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF.SendWire

open DY.Libsignal.TripleRatchet (anyEventOnTrace_eq_at?)
open Symbolic.Swarm.CREF.TR (Runs)
open Symbolic.Swarm.COMPOSED.CompTrace (run_bind_fst run_bind_snd)
cref_open
open DY DY.Comparse DY.Libsignal DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.TripleRatchet (TRState TREvent SessionInfo isCurrentSnapshot skippedKeyUsedB
  receiverKeyUsedB anyEventOnTrace kdfCk u32Max)
open Symbolic.Swarm.CREF.Stage1Wire

abbrev StEntry := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)
abbrev TREntry := DY.ProtocolEvent.ExecEntryT TREvent

private theorem sw_append_length {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).length = tr.length + 1 := by
  rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

theorem at?_append_of_lt {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) {i : Nat} (hi : i < tr.length) :
    ((tr.append e).at? i : Option E2) = (tr.at? i : Option E2) :=
  TR.RecvDec.at?_append_of_lt tr e hi

theorem at?_append_eq_some {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
    {i : Nat} (hi : i = tr.length) : ((tr.append e).at? i : Option E) = some e :=
  TR.at?_append_eq tr e hi

theorem at?_append_eq_none {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) {i : Nat} (hi : i = tr.length)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E2) = none) :
    ((tr.append e).at? i : Option E2) = none := by
  subst hi; simp [Trace.at?, DY.Trace.append_eq_1, DY.Trace.at_eq_2, DY.Trace.length_eq_2, hnone]

theorem at?_eq_none_of_not_lt {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) {i : Nat}
    (h : ¬ i < tr.length) : (tr.at? i : Option E) = none := by
  simp [Trace.at?, h]

theorem at?_append_non_entry {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E2) = none)
    (i : Nat) : ((tr.append e).at? i : Option E2) = (tr.at? i : Option E2) :=
  TR.RecvDec.at?_append_non_entry tr e hnone i

theorem run_bind_pure_val {α : Type} (x : Traceful α) (tr : ExecTrace) :
    ((x >>= fun _ => pure ()).run tr).2.val = (x.run tr).2.val :=
  TR.RecvDec.run_bind_pure_val x tr

theorem getLocalState_fst (me : Participant) (stH : Nat) (tr : ExecTrace) :
    ((PersistentLocalState.getLocalState me stH : Traceful TRState).run tr).1 =
      match (tr.at? stH : Option StEntry) with
      | some ⟨⟨p, st⟩⟩ => if p = me then some st else none
      | none => none :=
  Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_fst me stH tr

theorem getLocalState_run_eq_self (me : Participant) (stH : Nat) (tr : ExecTrace) :
    ((PersistentLocalState.getLocalState me stH : Traceful TRState).run tr).2.val = tr :=
  TR.RecvDec.getLocalState_snd me stH tr

private def Fails {α : Type} (x : Traceful α) (tr tr' : ExecTrace) : Prop :=
  (x.run tr).1 = none ∧ (x.run tr).2.val = tr'

private theorem Fails.bind_left {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr tr' : ExecTrace} (h : Fails x tr tr') : Fails (x >>= f) tr tr' :=
  ⟨by rw [run_bind_fst, h.1], by rw [run_bind_snd, h.1, h.2]⟩

private theorem Fails.bind_right {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr tr1 tr2 : ExecTrace} {a : α} (h1 : Runs x tr a tr1) (h2 : Fails (f a) tr1 tr2) :
    Fails (x >>= f) tr tr2 :=
  ⟨by rw [run_bind_fst, h1.1, h1.2]; exact h2.1, by rw [run_bind_snd, h1.1, h1.2]; exact h2.2⟩

private theorem Runs.of_eq {α : Type} {x : Traceful α} {tr tr1 tr2 : ExecTrace} {a1 a2 : α}
    (h : Runs x tr a1 tr1) (ha : a1 = a2) (ht : tr1 = tr2) : Runs x tr a2 tr2 := by
  subst ha; subst ht; exact h

theorem encryptFail_next_cases (me : Participant) (stateIdx coinsLen : Nat) (tr : ExecTrace) :
    (Move.encryptFail me stateIdx coinsLen).next tr = tr ∨ ∃ st : TRState,
      (Move.encryptFail me stateIdx coinsLen).next tr =
        ((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨coinsLen⟩ : DY.Random.ExecEntryT)).append
          (⟨(Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1⟩ :
            Network.ExecEntryT) := by
  have htl : Runs TripleRatchet.traceLength tr tr.length tr := by
    unfold Runs TripleRatchet.traceLength; rw [Traceful.run_mk]; exact ⟨rfl, rfl⟩
  rcases hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 with
    _ | st
  · exact Or.inl (Fails.bind_right htl (Fails.bind_left
      (show Fails (TripleRatchet.messageEncrypt me stateIdx coinsLen (tr.length + 3)) tr tr from
        Fails.bind_left ⟨hst, getLocalState_run_eq_self me stateIdx tr⟩))).2
  · by_cases hns : st.ns = TripleRatchet.u32Max
    · exact Or.inl (Fails.bind_right htl (Fails.bind_left
        (show Fails (TripleRatchet.messageEncrypt me stateIdx coinsLen (tr.length + 3)) tr tr from
          Fails.bind_right ⟨hst, getLocalState_run_eq_self me stateIdx tr⟩
            (Fails.bind_left (by constructor <;> simp [_root_.guard, hns, Traceful.run_failure]))))).2
    · refine Or.inr ⟨st, (Fails.bind_right htl (Fails.bind_left ?_)).2⟩
      show Fails (TripleRatchet.messageEncrypt me stateIdx coinsLen (tr.length + 3)) tr _
      unfold TripleRatchet.messageEncrypt
      refine Fails.bind_right ⟨hst, getLocalState_run_eq_self me stateIdx tr⟩
        (Fails.bind_right (Runs.guard tr hns) (Fails.bind_right (Runs.genRand tr 32)
          (Fails.bind_right (Runs.of_eq (Runs.genRand _ coinsLen) (by rw [sw_append_length]) rfl)
            (Fails.bind_right (Runs.sendMessage _ _) (Fails.bind_left ?_)))))
      simp only [Fails, DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1]
      exact ⟨by rw [run_bind_fst, Traceful.run_mk,
          at?_eq_none_of_not_lt _ (by simp only [sw_append_length]; omega)],
        by rw [run_bind_snd, Traceful.run_mk,
          at?_eq_none_of_not_lt _ (by simp only [sw_append_length]; omega)]; rfl⟩

/-- The 7-entry trace resulting from `Move.encrypt me stateIdx coinsLen (tr.length + 2) wrap`. -/
@[expose] def encTr (tr : ExecTrace) (me : Participant) (stateIdx coinsLen : Nat)
    (st : TRState) : ExecTrace :=
  let m := randTerm tr.length 32
  let (_, key, _) := Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)
  let (_, seed) := TripleRatchet.kdfCk st.cks
  ((((((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨coinsLen⟩ : DY.Random.ExecEntryT)).append
    (⟨key⟩ : Network.ExecEntryT)).append
    (⟨TREvent.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns m⟩ : TREntry)).append
    (⟨TREvent.MessageKey (st.sessionInfo me) .sender seed key st.ns st.rIdx stateIdx⟩ :
      TREntry)).append
    (⟨⟨me, encSt st coinsLen tr.length⟩⟩ : StEntry)).append
    (⟨encMsg st coinsLen tr.length⟩ : Network.ExecEntryT)

theorem encTr_length (tr : ExecTrace) (me : Participant) (stateIdx coinsLen : Nat) (st : TRState) :
    (encTr tr me stateIdx coinsLen st).length = tr.length + 7 := by
  unfold encTr; simp only [sw_append_length]

private theorem encrypt_runs_of_some {me : Participant} {stateIdx coinsLen : Nat} {tr : ExecTrace}
    {st : TRState}
    (hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 =
      some st)
    (hns : st.ns ≠ TripleRatchet.u32Max) :
    Runs (TripleRatchet.messageEncrypt me stateIdx coinsLen (tr.length + 2)) tr
      (tr.length + 6) (encTr tr me stateIdx coinsLen st) := by
  have hlog : ∀ (ev : TREvent) (t : ExecTrace),
      Runs (DY.ProtocolEvent.logEvent ev : Traceful Unit) t () (t.append (⟨ev⟩ : TREntry)) :=
    fun ev t => by rw [DY.ProtocolEvent.logEvent_eq_1]; exact Runs.bind (Runs.appendEntry t _) (Runs.pure () _)
  have hst_store : ∀ (t : ExecTrace) (s : TRState),
      Runs (PersistentLocalState.storeLocalState me s : Traceful Nat) t t.length
        (t.append (⟨⟨me, s⟩⟩ : StEntry)) := fun t s => by
    rw [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1]
    exact Runs.appendEntry t _
  have hkey : ((((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append
      (⟨coinsLen⟩ : DY.Random.ExecEntryT)).append
      (⟨(Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1⟩ :
        Network.ExecEntryT)).at? (tr.length + 2) : Option Network.ExecEntryT) =
      some ⟨(Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1⟩ :=
    at?_append_eq_some _ _ (by simp only [sw_append_length])
  unfold TripleRatchet.messageEncrypt TripleRatchet.logMessageKeyAndStore
    encTr encSt encMsg encMac encWire; dsimp only
  refine Runs.bind ⟨hst, getLocalState_run_eq_self me stateIdx tr⟩
    (Runs.bind (Runs.guard _ hns) (Runs.bind (Runs.genRand _ _)
      (Runs.bind (Runs.of_eq (Runs.genRand _ _) (by rw [sw_append_length]) rfl)
        (Runs.bind (Runs.sendMessage _ _)
          (Runs.bind (by rw [DY.Network.receiveMessage_eq_1]; exact Runs.bind (Runs.getEntry hkey) (Runs.pure _ _))
            (Runs.bind (hlog _ _)
              (Runs.bind (Runs.bind (hlog _ _) (hst_store _ _))
                (Runs.of_eq (Runs.sendMessage _ _) (by simp only [sw_append_length]) rfl))))))))

theorem encrypt_ok_of_some {me : Participant} {stateIdx coinsLen : Nat} {tr : ExecTrace}
    {st : TRState}
    (hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 =
      some st)
    (hns : st.ns ≠ TripleRatchet.u32Max) :
    ((TripleRatchet.messageEncrypt me stateIdx coinsLen (tr.length + 2)).run tr).1 =
      some (tr.length + 6) :=
  (encrypt_runs_of_some hst hns).1

theorem encrypt_next_of_some {me : Participant} {stateIdx coinsLen : Nat} {tr : ExecTrace}
    {st : TRState}
    (hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 =
      some st)
    (hns : st.ns ≠ TripleRatchet.u32Max) :
    (Move.encrypt me stateIdx coinsLen (tr.length + 2) none).next tr =
      encTr tr me stateIdx coinsLen st :=
  (run_bind_pure_val _ tr).trans (encrypt_runs_of_some hst hns).2

theorem encrypt_wrap_next_of_some {me : Participant} {stateIdx coinsLen : Nat}
    {wrap : Option (Nat × Nat)} {tr : ExecTrace} {st : TRState}
    (hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hns : st.ns ≠ TripleRatchet.u32Max) :
    (Move.encrypt me stateIdx coinsLen (tr.length + 2) wrap).next tr =
      encTr tr me stateIdx coinsLen st :=
  encrypt_next_of_some hst hns

/-! ## `ModelRun` preservation -/

private theorem modelRun_snoc_wire {r : ProtocolSetup} {ms : List Move} {m : Move}
    (hrun : ModelRun r ms) (hset : m.isSetup = false)
    (hreach : (m.next (runTraceMoves r ms)).Reachable reachability)
    (hanch : m.LogsSessionCompletion (runTraceMoves r ms))
    (hcc : compromisesCurrentFrom (runTraceMoves r ms) [m] = true)
    (hos : ownSaltsFrom (runTraceMoves r ms) [m] = true)
    (hpeer : m.MatchesSetupPeer r)
    (hcur : ∀ p k b, m.stateLoad? = some (p, k, b) →
      isCurrentSnapshot (runTraceMoves r ms) k = true) :
    ModelRun r (ms ++ [m]) :=
  modelRun_snoc_of_old hrun
    ⟨hrun.1, fun m' hm' => (List.mem_append.mp hm').elim (hrun.2.1 m')
        (fun h => List.mem_singleton.mp h ▸ hset),
      ⟨TR.runTrace_snoc r ms m ▸ hreach,
        (movesAnchored_append ms [m] (setupTrace r)).mpr ⟨hrun.2.2.1.2.1, hanch, trivial⟩⟩,
      by rw [compromisesCurrentFrom_append, hrun.2.2.2.1]; exact hcc,
      by rw [ownSaltsFrom_append, hrun.2.2.2.2.1]; exact hos⟩
    hpeer (stateFaithful_snoc_of_isCurrentSnapshot hrun.2.2.2.2.2.2 hcur)

theorem modelRun_snoc_encrypt_wrap {r₀ : ProtocolSetup} {ms : List Move} {p : Participant}
    {stateIdx coinsLen : Nat} {wrap : Option (Nat × Nat)}
    (hrun : ModelRun r₀ ms) (hcur : isCurrentSnapshot (runTraceMoves r₀ ms) stateIdx = true) :
    ModelRun r₀
      (ms ++ [Move.encrypt p stateIdx coinsLen ((runTraceMoves r₀ ms).length + 2) wrap]) := by
  refine modelRun_snoc_wire hrun rfl ?_ trivial rfl (by simp [ownSaltsFrom])
    (peerOk_of_not_start r₀ (by nofun) (by nofun))
    (fun _ _ _ h => by simp only [Move.stateLoad?, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.1 ▸ hcur)
  show ((TripleRatchet.messageEncrypt p stateIdx coinsLen ((runTraceMoves r₀ ms).length + 2) >>=
    fun _ => pure ()).run (runTraceMoves r₀ ms)).2.val.Reachable reachability
  rw [run_bind_pure_val]
  exact (Traceful.PreservesReachability_base TripleRatchet.messageEncrypt.reachability
    reachability (p, stateIdx, coinsLen, (runTraceMoves r₀ ms).length + 2)
    (runTraceMoves r₀ ms) hrun.2.2.1.1 hcur).1

/-! ## Visible entries, exposures, and `encTr` invariance -/

@[expose] def trLayout : VisEventKind → VisByteLayout
  | .send | .recv => .whisper | .leak => .leakRecord | _ => .single

@[expose] def trEntry (k : VisEventKind) (t : DY.Bytes) : VisEntry := ⟨k, [t], trLayout k, none⟩

private theorem newIndices_encTr (tr : ExecTrace) (me : Participant)
    (stateIdx coinsLen : Nat) (st : TRState) :
    newIndices tr (encTr tr me stateIdx coinsLen st) =
      [tr.length, tr.length + 1, tr.length + 2, tr.length + 3,
       tr.length + 4, tr.length + 5, tr.length + 6] := by
  unfold newIndices; rw [encTr_length, Nat.add_sub_cancel_left]; rfl

local macro "encTr_at?_tac" : tactic => `(tactic| (
  unfold encTr; dsimp only
  repeat (rw [at?_append_of_lt _ _ (by simp only [sw_append_length]; omega)])
  first
  | exact at?_append_eq_some _ _ (by simp only [sw_append_length])
  | exact at?_append_eq_none _ _ (by simp only [sw_append_length]) rfl))

theorem newRandoms_encTr (tr : ExecTrace) (me : Participant) (stateIdx coinsLen : Nat)
    (st : TRState) :
    newRandoms tr (encTr tr me stateIdx coinsLen st) =
      [(randTerm tr.length 32, 32), (randTerm (tr.length + 1) coinsLen, coinsLen)] := by
  have hnone : ∀ k, k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 →
      ((encTr tr me stateIdx coinsLen st).at? (tr.length + k) : Option DY.Random.ExecEntryT) =
        none := by
    intro k hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> encTr_at?_tac
  unfold newRandoms; rw [newIndices_encTr]
  simp only [List.filterMap_cons, List.filterMap_nil, Option.map,
    show ((encTr tr me stateIdx coinsLen st).at? tr.length : Option DY.Random.ExecEntryT) =
      some ⟨32⟩ by encTr_at?_tac,
    show ((encTr tr me stateIdx coinsLen st).at? (tr.length + 1) : Option DY.Random.ExecEntryT) =
      some ⟨coinsLen⟩ by encTr_at?_tac,
    hnone 2 (by omega), hnone 3 (by omega), hnone 4 (by omega), hnone 5 (by omega),
    hnone 6 (by omega)]

theorem exposures_encTr (tr : ExecTrace) (me : Participant) (stateIdx coinsLen : Nat)
    (st : TRState) :
    exposures tr (encTr tr me stateIdx coinsLen st) = [] := by
  refine _root_.Symbolic.Swarm.CREF.exposures_eq_nil fun j hj => ?_
  rw [newIndices_encTr] at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  refine ⟨?_, ?_⟩
  · have hj_ge : ¬ j < tr.length := by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    unfold pqExposureAt encTr; simp only [DY.Trace.getEventAt_eq_1]
    repeat rw [at?_append_non_entry _ _ rfl]
    rw [at?_eq_none_of_not_lt tr hj_ge]
  · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      unfold trExposureAt encTr; dsimp only; simp only [DY.Trace.getEventAt_eq_1]
      repeat rw [at?_append_of_lt _ _ (by simp only [sw_append_length]; omega)]
      first
      | rw [at?_append_eq_none _ _ (by simp only [sw_append_length]) rfl]
      | rw [at?_append_eq_some _ _ (by simp only [sw_append_length])]

theorem visOf_encrypt_aux {me : Participant} {stateIdx coinsLen : Nat}
    {wrap : Option (Nat × Nat)} {tr : ExecTrace} {st : TRState}
    (hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 =
      some st)
    (hns : st.ns ≠ TripleRatchet.u32Max) :
    (Move.encrypt me stateIdx coinsLen (tr.length + 2) wrap).vis tr =
      encDraws [(randTerm tr.length 32, 32), (randTerm (tr.length + 1) coinsLen, coinsLen)] ++
        match wrap with
        | none => [trEntry .send (encMsg st coinsLen tr.length)]
        | some (ekIdx, ctIdx) =>
          [⟨.send, received tr [ekIdx, ctIdx] ++ [encMsg st coinsLen tr.length],
            .preKeySend, none⟩] := by
  have hlast : lastSent tr (encTr tr me stateIdx coinsLen st) =
      some (encMsg st coinsLen tr.length) := by
    have hlt : tr.length < (encTr tr me stateIdx coinsLen st).length := by rw [encTr_length]; omega
    have hsub : (encTr tr me stateIdx coinsLen st).length - 1 = tr.length + 6 := by
      rw [encTr_length]; omega
    have hm : ((encTr tr me stateIdx coinsLen st).at? (tr.length + 6) :
        Option Network.ExecEntryT) = some ⟨encMsg st coinsLen tr.length⟩ := by encTr_at?_tac
    unfold lastSent; simp only [DY.Trace.getMessageSentAt_eq_1]
    rw [ite_eq_left_iff.mpr fun h => absurd hlt h, hsub, hm]
  show encVis tr _ wrap true ++ exposures tr _ = _
  rw [encrypt_wrap_next_of_some (wrap := wrap) hst hns, exposures_encTr, List.append_nil]
  unfold encVis encSend; rw [newRandoms_encTr, hlast]; cases wrap <;> rfl

theorem visOf_encrypt_zero {me : Participant} {stateIdx : Nat} {tr : ExecTrace} {st : TRState}
    (hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hns : st.ns ≠ TripleRatchet.u32Max) :
    (Move.encrypt me stateIdx 0 (tr.length + 2) none).vis tr =
      [trEntry .pt (randTerm tr.length 32), trEntry .send (encMsg st 0 tr.length)] := by
  rw [visOf_encrypt_aux hst hns]; rfl

theorem visOf_encrypt_ne_zero {me : Participant} {stateIdx coinsLen : Nat} {tr : ExecTrace}
    {st : TRState}
    (hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hns : st.ns ≠ TripleRatchet.u32Max) (hc : coinsLen ≠ 0) :
    (Move.encrypt me stateIdx coinsLen (tr.length + 2) none).vis tr =
      [trEntry .pt (randTerm tr.length 32), trEntry .rng (randTerm (tr.length + 1) coinsLen),
        trEntry .send (encMsg st coinsLen tr.length)] := by
  rw [visOf_encrypt_aux hst hns]; simp [encDraws, hc, rngEntry, trEntry, trLayout]

theorem at?_encTr_of_lt {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (me : Participant)
    (stateIdx coinsLen : Nat) (st : TRState) {i : Nat} (hi : i < tr.length) :
    ((encTr tr me stateIdx coinsLen st).at? i : Option E) = (tr.at? i : Option E) := by
  unfold encTr; dsimp only
  repeat rw [at?_append_of_lt _ _ (by simp only [sw_append_length]; omega)]
  exact at?_append_of_lt _ _ hi

theorem getMessageSentAt_encTr_of_some {tr : ExecTrace} {p : Participant} {stateIdx cLen j : Nat}
    {st : TRState} {x : DY.Bytes} (h : tr.getMessageSentAt j = some x) :
    (encTr tr p stateIdx cLen st).getMessageSentAt j = some x := by
  simp only [DY.Trace.getMessageSentAt_eq_1] at h ⊢
  rcases hat : (tr.at? j : Option DY.Network.ExecEntryT) with _ | e
  · rw [hat] at h; cases h
  · have hlt := DY.Trace.at?_eq_some_implies_length_le (EntryT := DY.Network.ExecEntryT) tr j
    rw [hat] at hlt; rw [at?_encTr_of_lt _ _ _ _ _ hlt]; exact h

private theorem someEventOnTraceB_encTr (tr : ExecTrace) (me : Participant)
    (stateIdx coinsLen : Nat) (st : TRState) (p : TREvent → Bool)
    (hp1 : p (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm tr.length 32)) = false)
    (hp2 : p (.MessageKey (st.sessionInfo me) .sender (TripleRatchet.kdfCk st.cks).2
      (Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1
      st.ns st.rIdx stateIdx) = false) :
    anyEventOnTrace TREvent (encTr tr me stateIdx coinsLen st) p =
      anyEventOnTrace TREvent tr p := by
  rw [anyEventOnTrace_eq_at?, anyEventOnTrace_eq_at?, encTr_length]
  apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_range]
  refine ⟨fun ⟨i, hi, hp⟩ => ?_, fun ⟨i, hi, hp⟩ =>
    ⟨i, by omega, by rwa [at?_encTr_of_lt _ _ _ _ _ hi]⟩⟩
  by_cases hlt : i < tr.length
  · exact ⟨i, hlt, by rwa [at?_encTr_of_lt _ _ _ _ _ hlt] at hp⟩
  · have hcases : i = tr.length ∨ i = tr.length + 1 ∨ i = tr.length + 2 ∨ i = tr.length + 3 ∨
        i = tr.length + 4 ∨ i = tr.length + 5 ∨ i = tr.length + 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      unfold encTr at hp; dsimp only at hp
      repeat rw [at?_append_of_lt _ _ (by simp only [sw_append_length]; omega)] at hp
      first
      | (rw [at?_append_eq_none _ _ (by simp only [sw_append_length]) rfl] at hp; simp at hp)
      | (rw [at?_append_eq_some _ _ (by simp only [sw_append_length])] at hp; simp [hp1, hp2] at hp)

theorem skippedKeyUsedB_encTr (tr : ExecTrace) (me : Participant) (stateIdx coinsLen : Nat)
    (st : TRState) (skIdx : Nat) :
    skippedKeyUsedB (encTr tr me stateIdx coinsLen st) skIdx = skippedKeyUsedB tr skIdx :=
  someEventOnTraceB_encTr tr me stateIdx coinsLen st _ rfl rfl

theorem receiverKeyUsedB_encTr (tr : ExecTrace) (me : Participant) (stateIdx coinsLen : Nat)
    (st : TRState) (s : SessionInfo) (seed : DY.Bytes) (cnt : UInt32) (rIdx : Nat) :
    receiverKeyUsedB (encTr tr me stateIdx coinsLen st) s seed cnt rIdx =
      receiverKeyUsedB tr s seed cnt rIdx :=
  someEventOnTraceB_encTr tr me stateIdx coinsLen st _ rfl rfl

end Symbolic.Swarm.CREF.SendWire
