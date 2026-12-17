/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Shared.Composed.HonestSession -- proof-setup: allow-public-import
import Symbolic.Proofs.Tests.Shared.Composed.Adversary
import Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas
public import DyLeanLemmas.DY.Trace.Basic
public import DyLeanLemmas.DY.Actions.ProtocolEvent

public section

set_option autoImplicit false

/-!
# Shared Handshake Session-State Exposure Witness Traces

Constructs three reachable, compromise-free witness traces extending the honest handshake trace
`t8`: `trExpSpqrA` (exposing Alice's initial SPQR state `stA0.spqr` to reveal `keys1.pqr`),
`trExpSpqrB` (exposing Bob's stored SPQR state `stB1.spqr` to reveal `keys1.pqr`), and `trExpCkrA`
(exposing Alice's initial receiving chain key on `stA0` to reveal `keys1.ck`).
-/

namespace Symbolic.Proofs.Tests.Shared.ExplanationTightness.HandshakeTraces

open Symbolic.Proofs.DyWP.ComposedWP (PQXDHEntry append2_snd_at at?_mono
  eventLoggedAt_append_other eventLoggedAt_append_same eventLoggedAt_mono messageSentAt_of_at?)
open Symbolic.Proofs.Tests.Shared.Composed.Adversary (not_tr_logged trEvIdx_t8)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (cA0 dhsA ikA ikB keys1 o1 pqm0 pqskB spkB stA0 stB0' stB1 t1_eq t2_eq t3_eq t4 t4_eq t4_length t5
   t5_stA0_at t6 t7 t8 t8_aliceDone_at t8_bobDone_at t8_length t8_noCompromise t8_reach t8_stB1_at)
open Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas (attacker_knows_spqrInit_args
  attacker_knows_spqrRecv_args)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (EvC EvT NetE Runs Runs.exposeCkr Runs.exposeSpqr
  aliceSt aliceTr aliceTrOpt encTr encTr_le exposeCkrTr exposeKey_reachable exposeSpqrTr
  exposeSpqr_reachable genPQPrekeyTr genSignedPrekeyTr reach_of_runs registerIdentityTr rnd
  runs_cast)
open DY DY.DiffieHellman DY.PQKem DY.Libsignal DY.Libsignal.Composed DY.Libsignal.Composed.Security
open TripleRatchet (SessionInfo TREvent spqrA2B spqrB2A findRecvChain)
open PQXDH (PQXDHEvent AliceHandshakeWasCompromised BobHandshakeWasCompromised NoCompromise
  FSPremise HNDLPremise SIPremise)

/-! ## Event-Collection Helpers and Compromise-Absence Corollaries -/

/-- Collects all events of type `E` logged on `tr` (newest first). -/
@[expose] def eventsOn (E : Type) [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT E)] :
    ExecTrace → List E
  | .nil => []
  | .snoc tr entry =>
    match (TraceEntryHas.proj entry : Option (ProtocolEvent.ExecEntryT E)) with
    | some ⟨ev⟩ => ev :: eventsOn E tr
    | none => eventsOn E tr

theorem mem_eventsOn_of_loggedAt {E : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT E)]
    {ev : E} {i : Nat} : ∀ {tr : ExecTrace}, tr.EventLoggedAt ev i → ev ∈ eventsOn E tr
  | .nil, h =>
    absurd (DY.Trace.length_eq_1 ▸ Trace.EventLoggedAt_implies_i_le_length ev i _ h)
      (Nat.not_lt_zero i)
  | .snoc tr entry, h => by
    have hlt : i < (Trace.snoc tr entry).length := Trace.EventLoggedAt_implies_i_le_length ev i _ h
    have hlen : (Trace.snoc tr entry).length = tr.length + 1 := DY.Trace.length_eq_2 tr entry
    rcases (show i < tr.length ∨ i = tr.length by omega) with hi | rfl
    · have hmem := mem_eventsOn_of_loggedAt
        (Trace.EventLoggedAt_le' ev i tr (Trace.snoc tr entry) hi
          (Trace.le.extend tr tr entry (Trace.le_refl tr)) h)
      dsimp only [eventsOn]; split
      · exact List.mem_cons_of_mem _ hmem
      · exact hmem
    · simp only [DY.Trace.EventLoggedAt_eq_1, Trace.at?, hlt, ↓reduceDIte, DY.Trace.at_eq_2] at h
      dsimp only [eventsOn]; rw [h]; exact List.Mem.head _

theorem hs_mem {tr : ExecTrace} {l : List (SessionInfo × Nat)}
    (hl : (eventsOn ComposedEvent tr).filterMap
      (fun | ComposedEvent.HandshakeSession s j => some (s, j)) = l)
    {s : SessionInfo} {j : Nat} (h : tr.EventLogged (ComposedEvent.HandshakeSession s j)) :
    (s, j) ∈ l :=
  let ⟨_, hi⟩ := h
  hl ▸ List.mem_filterMap.mpr ⟨_, mem_eventsOn_of_loggedAt hi, rfl⟩

private theorem withSpqrStateArg {P : Prop}
    (f : [AttackerKnowledge.Has Spqr.spqrStateArg.attackerKnowledge] → P) : P := by
  have hstep : AttackerKnowledge.HasStep Spqr.spqrStateArg.attackerKnowledge Spqr.attackerKnowledge :=
    inferInstance
  have hhas : AttackerKnowledge.Has Spqr.attackerKnowledge := inferInstance
  exact @f ⟨fun p b hb => hhas.pf p b (hstep.pf p b hb)⟩

theorem ak_spqrInit_authKey {tr : ExecTrace} {authKey params : Bytes}
    (h : (Spqr.spqrInit authKey params).AttackerKnows tr) : authKey.AttackerKnows tr :=
  withSpqrStateArg (attacker_knows_spqrInit_args authKey params tr h).1

theorem not_thm7Excuse_of_noCompromise {tr : ExecTrace} (hno : NoCompromise tr)
    {b : Participant} {ikB spk pqpk : Bytes} {i : Nat} :
    ¬ AliceHandshakeWasCompromised b ikB spk pqpk i tr := by
  rintro (⟨j, hj, _⟩ | ⟨j, hj, _⟩)
  · exact hno.1 b ikB ⟨j, hj⟩
  · exact hno.2.2.2.2.1 ⟨j, hj⟩

theorem not_thm9Excuse_of_noCompromise {tr : ExecTrace} (hno : NoCompromise tr)
    {b a : Participant} {ikB ikA spk pqpk : Bytes} {opk : Option Bytes} {i : Nat} :
    ¬ BobHandshakeWasCompromised b a ikB ikA spk pqpk opk i tr := by
  rintro ((⟨j, hj, _⟩ | ⟨j, hj, _⟩ | ⟨j, hj, _⟩) | ⟨hI, _⟩ | ⟨hD, _⟩)
  · exact hno.1 a ikA ⟨j, hj⟩
  · exact hno.2.1 b spk ⟨j, hj⟩
  · exact hno.2.2.2.2.1 ⟨j, hj⟩
  · exact hno.1 b ikB hI
  · exact hno.2.2.2.2.1 hD

theorem fsPremise_of_noCompromise {tr : ExecTrace} (hno : NoCompromise tr)
    (a b : Participant) (ikA ikB spk pqpk : Bytes) (i : Nat) :
    FSPremise a b ikA ikB spk pqpk i tr :=
  ⟨fun j hj => (hno.1 a ikA ⟨j, hj⟩).elim, fun j hj => (hno.1 b ikB ⟨j, hj⟩).elim,
   hno.2.1 b spk, hno.2.2.1 b pqpk, hno.2.2.2.2.1, hno.2.2.2.2.2⟩

theorem hndlPremise_of_noCompromise {tr : ExecTrace} (hno : NoCompromise tr)
    (a b : Participant) (ikA ikB spk pqpk : Bytes) (i : Nat) :
    HNDLPremise a b ikA ikB spk pqpk i tr :=
  ⟨fun j hj => (hno.2.2.2.2.1 ⟨j, hj⟩).elim, hno.2.2.2.2.2, hno.1 a ikA, hno.1 b ikB,
   hno.2.1 b spk, hno.2.2.1 b pqpk⟩

theorem siPremise_of_noCompromise {tr : ExecTrace} (hno : NoCompromise tr)
    (a b : Participant) (ikA ikB spk pqpk : Bytes) (opk : Option Bytes) :
    SIPremise a b ikA ikB spk pqpk opk tr :=
  ⟨hno.1 a ikA, hno.1 b ikB, hno.2.2.2.2.1, hno.2.2.2.2.2,
   fun s hs => (hno.2.1 b s hs).elim, fun q hq => (hno.2.2.1 b q hq).elim,
   fun o ho => (hno.2.2.2.1 b o ho).elim⟩

/-! ## Bundled `t8`-Extension Exposure Witnesses -/

/-- Bundled witness facts for a single TR exposure appended to `t8`. -/
structure ExpT8Wit (tr : ExecTrace) (ev₀ : TREvent) (k : Bytes) : Prop where
  reach : tr.Reachable reachability
  aliceDone : tr.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB)
    (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 27
  bobDone : tr.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA)
    (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 47
  knows : k.AttackerKnows tr
  noComp : NoCompromise tr
  sessions : (eventsOn ComposedEvent tr).filterMap
    (fun | ComposedEvent.HandshakeSession s j => some (s, j)) =
      [(stB0'.sessionInfo "bob", 47), (stA0.sessionInfo "alice", 27)]
  noOtherExp : ∀ {ev : TREvent}, tr.EventLogged ev → ev = ev₀ ∨
    match ev with
    | .ExposedDHs .. | .ExposedRK .. | .ExposedCKs .. | .ExposedCKr .. | .ExposedMK ..
    | .ExposedSpqr .. => False
    | _ => True

private theorem eventsOn_append_non {E X : Type}
    [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT E)] [ExecTraceTypes.Has X]
    (tr : ExecTrace) (x : X) (hnone : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) :
      Option (ProtocolEvent.ExecEntryT E)) = none) :
    eventsOn E (tr.append x) = eventsOn E tr := by
  rw [DY.Trace.append_eq_1]; dsimp only [eventsOn]; rw [hnone]

private theorem eventsOn_append_evc (tr : ExecTrace) (ev : ComposedEvent) :
    eventsOn ComposedEvent (tr.append (EvC ev)) = ev :: eventsOn ComposedEvent tr := by
  rw [DY.Trace.append_eq_1]; rfl

private theorem eventsOn_t8_composed : eventsOn ComposedEvent t8 =
    [ComposedEvent.HandshakeSession (stB0'.sessionInfo "bob") 47,
     ComposedEvent.HandshakeSession (stA0.sessionInfo "alice") 27] := by
  dsimp only [t8, t7, t6, encTr, t5, aliceTr, aliceTrOpt]
  have hd : rnd (t4.length + 2) 32 = dhsA := by rw [t4_length]
  have h5 : t4.length + 5 = 27 := by rw [t4_length]
  repeat rw [eventsOn_append_non _ _ rfl]
  rw [eventsOn_append_evc]
  repeat rw [eventsOn_append_non _ _ rfl]
  rw [eventsOn_append_evc, hd, h5]
  change ComposedEvent.HandshakeSession (stB0'.sessionInfo "bob") 47 ::
    ComposedEvent.HandshakeSession (stA0.sessionInfo "alice") 27 :: eventsOn ComposedEvent _ = _
  rw [t4_eq, t3_eq, t2_eq, t1_eq]
  dsimp only [genPQPrekeyTr, genSignedPrekeyTr, registerIdentityTr]
  repeat rw [eventsOn_append_non _ _ rfl]
  rfl

private theorem noCompromise_append_non {X : Type} [ExecTraceTypes.Has X] {tr : ExecTrace} {x : X}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) :
      Option PQXDHEntry) = none) (h : NoCompromise tr) : NoCompromise (tr.append x) :=
  let lift {ev} (hn : ¬ tr.EventLogged ev) : ¬ (tr.append x).EventLogged ev :=
    fun ⟨i, hi⟩ => hn ⟨i, eventLoggedAt_append_other hnone hi⟩
  ⟨fun p k => lift (h.1 p k), fun b k => lift (h.2.1 b k), fun b k => lift (h.2.2.1 b k),
   fun b k => lift (h.2.2.2.1 b k), lift h.2.2.2.2.1, lift h.2.2.2.2.2⟩

private theorem mkExpT8Wit {ev₀ : TREvent} {val k : Bytes}
    (hreach : ((t8.append (EvT ev₀)).append (NetE val)).Reachable reachability)
    (hknows : val.AttackerKnows ((t8.append (EvT ev₀)).append (NetE val)) →
      k.AttackerKnows ((t8.append (EvT ev₀)).append (NetE val))) :
    ExpT8Wit ((t8.append (EvT ev₀)).append (NetE val)) ev₀ k := by
  have hle : t8 ≤ (t8.append (EvT ev₀)).append (NetE val) := by dy_le
  refine ⟨hreach, eventLoggedAt_mono hle t8_aliceDone_at, eventLoggedAt_mono hle t8_bobDone_at,
    hknows (Trace.MessageSentAt_implies_AttackerKnows _ _ _
      (messageSentAt_of_at? (append2_snd_at t8 _ _ (by rw [t8_length])))),
    noCompromise_append_non rfl (noCompromise_append_non rfl t8_noCompromise),
    by rw [eventsOn_append_non _ _ rfl, eventsOn_append_non _ _ rfl, eventsOn_t8_composed]; rfl,
    fun {ev} ⟨i, hi⟩ => ?_⟩
  rcases eventLoggedAt_append_same (eventLoggedAt_append_other rfl hi) with ⟨_, h8⟩ | ⟨_, heq⟩
  · right; cases ev <;> first | trivial | exact not_tr_logged trEvIdx_t8 rfl ⟨i, h8⟩
  · exact .inl heq.symm

private theorem t5_le_t8_local : t5 ≤ t8 :=
  Trace.le_trans _ _ _ (Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) (encTr_le _ _ _ _ _))
    (by dsimp only [t8]; dy_le)

/-- `t8` followed by `exposeSpqr "alice" 30` on `stA0` (`ExposedSpqr` at 54, network at 55). -/
@[expose] def trExpSpqrA : ExecTrace := exposeSpqrTr t8 "alice" stA0
/-- `t8` followed by `exposeSpqr "bob" 53` on `stB1` (`ExposedSpqr` at 54, network at 55). -/
@[expose] def trExpSpqrB : ExecTrace := exposeSpqrTr t8 "bob" stB1
/-- `t8` followed by `exposeKey "alice" 30 (.ckr (dhPk spkB))` on `stA0`. -/
@[expose] def trExpCkrA : ExecTrace := exposeCkrTr t8 "alice" stA0 cA0

theorem trExpSpqrA_wit : ExpT8Wit trExpSpqrA (.ExposedSpqr (stA0.sessionInfo "alice") stA0.spqr 1) keys1.pqr :=
  mkExpT8Wit (reach_of_runs (runs_cast (Runs.exposeSpqr (tr := t8) (stH := 30) (st := stA0)
      (at?_mono t5_le_t8_local t5_stA0_at)) (by rw [t8_length]) rfl) (exposeSpqr_reachable t8_reach))
    (ak_spqrInit_authKey (params := spqrA2B))

theorem trExpSpqrB_wit : ExpT8Wit trExpSpqrB (.ExposedSpqr (stB1.sessionInfo "bob") stB1.spqr 2) keys1.pqr :=
  mkExpT8Wit (reach_of_runs (runs_cast (Runs.exposeSpqr (tr := t8) (stH := 53) (st := stB1)
      t8_stB1_at) (by rw [t8_length]) rfl) (exposeSpqr_reachable t8_reach))
    fun h => withSpqrStateArg <| ak_spqrInit_authKey (params := spqrB2A)
      (attacker_knows_spqrRecv_args (Spqr.spqrInit keys1.pqr spqrB2A) pqm0 trExpSpqrB h).1

theorem trExpCkrA_wit : ExpT8Wit trExpCkrA (.ExposedCKr (stA0.sessionInfo "alice") keys1.ck 0 1) keys1.ck :=
  mkExpT8Wit (reach_of_runs (runs_cast (Runs.exposeCkr (tr := t8) (stH := 30) (st := stA0) (c := cA0)
      (pk := dhPk spkB) (at?_mono t5_le_t8_local t5_stA0_at)
      (by simp [findRecvChain, stA0, aliceSt, cA0]; rfl))
      (by rw [t8_length]) rfl) (exposeKey_reachable t8_reach))
    id

theorem trExpSpqrA_reach : trExpSpqrA.Reachable reachability := trExpSpqrA_wit.reach
theorem trExpSpqrA_aliceDone_at : trExpSpqrA.EventLoggedAt
    (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB) (kemPk pqskB) none
      o1.ek o1.ct keys1) 27 := trExpSpqrA_wit.aliceDone
theorem trExpSpqrA_knows_pqr : keys1.pqr.AttackerKnows trExpSpqrA := trExpSpqrA_wit.knows
theorem trExpSpqrA_noCompromise : NoCompromise trExpSpqrA := trExpSpqrA_wit.noComp

end Symbolic.Proofs.Tests.Shared.ExplanationTightness.HandshakeTraces
