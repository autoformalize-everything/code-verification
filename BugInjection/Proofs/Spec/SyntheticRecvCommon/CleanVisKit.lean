/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanTraceKit
public import Symbolic.Proofs.LegacyFromInit.Statement
import DY.Trace.Basic
import DY.Trace.Manipulation

/-!
# Shared Clean-Trace Visibility & `stepView` Lemmas (`CleanVisKit`)

Consolidates trace-entry projections, append-peel lemmas for `newRandoms`, `exposures`, `eventIdx`,
`receivedPlaintext`, `pendingPreKey`, generic `encTrGen_stepView_ok`, and honest-setup `t4`/`t5`
visibility facts (`t4_bundle_msgs`, `stepView_aliceStart_t4`, `pendingPreKey_t5_eq`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanVisKit

open scoped DY.Libsignal.Composed
open DY (Bytes Participant ExecTrace ExecTraceTypes)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk)
open DY.Libsignal.PQXDH (PQXDHEvent encodeEC encodeKEM)
open DY.Libsignal.TripleRatchet (TRState TREvent SessionInfo kdfCk)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement
  (Step VisEntry stepView aliceVis encDraws encSendEntry pendingPreKey sessionHasDecrypted
   lastSent newIndices newRandoms received receivedPlaintext eventIdx isAliceDone
   exposures pqExposureAt trExposureAt rngEntry kyberCoinEntries randTerm)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (RndE NetE EvP EvT EvC StT rnd encSt encMsg
   aliceTr aliceTrOpt registerIdentityTr genSignedPrekeyTr genPQPrekeyTr)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikB spkB spkNonce pqskB pqNonce dhsA t1 t2 t3 t4 t5 t4_length t5_length bh1 o1 stA0)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit
  (append_len le_append_of_le at?_mono at?_append_at at?_append_self_proj at?_append_of_lt
   encTrGen encTrGen_length encTrGen_le aliceTrOpt_le t4_entry_facts)

/-! ## 1. Trace-Entry Projections & Append-Peel Helpers -/

theorem entry_proj_at {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (j : Nat) {tr₀ tr' : ExecTrace} {e : E1}
    (hle : tr₀.append e ≤ tr') (hj : j = tr₀.length) :
    (tr'.at? j : Option E2) =
      DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) := by
  subst hj
  have hlt1 : tr₀.length < (tr₀.append e).length := by simp only [append_len, Nat.lt_succ_self]
  have hlt2 : tr₀.length < tr'.length := Nat.lt_of_lt_of_le hlt1 (DY.Trace.length_le _ _ hle)
  have hat_eq : tr'.at tr₀.length hlt2 = (tr₀.append e).at tr₀.length hlt1 :=
    (DY.Trace.at_le _ _ tr₀.length hlt1 hle).symm
  have h1 : (tr'.at? tr₀.length : Option E2) =
      DY.TraceEntryHas.proj (tr'.at tr₀.length hlt2) := by
    simp only [DY.Trace.at?, hlt2, ↓reduceDIte]
  have h2 : ((tr₀.append e).at? tr₀.length : Option E2) =
      DY.TraceEntryHas.proj ((tr₀.append e).at tr₀.length hlt1) := by
    simp only [DY.Trace.at?, hlt1, ↓reduceDIte]
  rw [h1, hat_eq, ← h2, at?_append_self_proj]

theorem entry_proj_none {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (j : Nat) {tr₀ tr' : ExecTrace} {e : E1}
    (hle : tr₀.append e ≤ tr') (hj : j = tr₀.length)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option E2) = none) :
    (tr'.at? j : Option E2) = none :=
  (entry_proj_at j hle hj).trans hnone

theorem pqExp_non {E : Type} [ExecTraceTypes.Has E]
    {tr₀ tr' : ExecTrace} {e : E} (j : Nat)
    (hle : tr₀.append e ≤ tr') (hj : j = tr₀.length)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none) :
    pqExposureAt tr' j = none := by
  unfold pqExposureAt
  have hat := entry_proj_at (E2 := DY.ProtocolEvent.ExecEntryT PQXDHEvent) j hle hj
  rw [hnone] at hat; simp [DY.Trace.getEventAt_eq_1, hat]

theorem trExp_non {E : Type} [ExecTraceTypes.Has E]
    {tr₀ tr' : ExecTrace} {e : E} (j : Nat)
    (hle : tr₀.append e ≤ tr') (hj : j = tr₀.length)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none) :
    trExposureAt tr' j = none := by
  unfold trExposureAt
  have hat := entry_proj_at (E2 := DY.ProtocolEvent.ExecEntryT TREvent) j hle hj
  rw [hnone] at hat; simp [DY.Trace.getEventAt_eq_1, hat]

theorem pendingPreKey_eq_none_of_receiver_mk {tr : ExecTrace} {stateIdx j : Nat}
    {me : Participant} {st : TRState} {seed pq : Bytes} {n : UInt32} {rIdx pIdx : Nat}
    (hat_st : tr.at? stateIdx = some (StT me st)) (hj : j < stateIdx)
    (hat_mk : tr.at? j =
      some (EvT (.MessageKey (st.sessionInfo me) .receiver seed pq n rIdx pIdx))) :
    pendingPreKey tr stateIdx = none := by
  have hdec : sessionHasDecrypted tr (st.sessionInfo me) stateIdx = true := by
    unfold sessionHasDecrypted
    refine List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
    simp [DY.Trace.getEventAt_eq_1, hat_mk, EvT]
  unfold pendingPreKey DY.ExecTrace.getLocalStateAt
  rw [hat_st]; dsimp only [StT, Option.map]; simp only [hdec, ↓reduceIte]

theorem getEventAt_of_le (E : Type) [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT E)]
    {ta tb : ExecTrace} (hle : ta ≤ tb) {i : Nat} (hlt : i < ta.length) :
    tb.getEventAt E i = ta.getEventAt E i := by
  have hlt2 : i < tb.length := Nat.lt_of_lt_of_le hlt (DY.Trace.length_le _ _ hle)
  simp only [DY.Trace.getEventAt_eq_1, DY.Trace.at?, hlt, hlt2, ↓reduceDIte,
    DY.Trace.at_le _ _ i hlt hle]

theorem newIndices_self (tr : ExecTrace) : newIndices tr tr = [] := by
  unfold newIndices; simp

theorem newIndices_append {E : Type} [ExecTraceTypes.Has E]
    {tr₀ tr : ExecTrace} (hle : tr₀ ≤ tr) (e : E) :
    newIndices tr₀ (tr.append e) = newIndices tr₀ tr ++ [tr.length] := by
  have hlen := DY.Trace.length_le _ _ hle
  unfold newIndices
  rw [append_len, show tr.length + 1 - tr₀.length = (tr.length - tr₀.length) + 1 by omega,
      ← List.range'_append_1]
  simp [show tr₀.length + (tr.length - tr₀.length) = tr.length by omega]

theorem mem_newIndices_lt {tr₀ tr : ExecTrace} {i : Nat}
    (hi : i ∈ newIndices tr₀ tr) : i < tr.length := by
  unfold newIndices at hi; have := List.mem_range'.mp hi; omega

private theorem list_filterMap_congr {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filterMap_cons, h x List.mem_cons_self]
    cases g x <;> simp [list_filterMap_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem filterMap_newIndices_append {α E : Type} [ExecTraceTypes.Has E]
    (f : ExecTrace → Nat → Option α)
    (hinv : ∀ (tr : ExecTrace) (e : E) (i : Nat), i < tr.length → f (tr.append e) i = f tr i)
    {tr₀ tr : ExecTrace} (hle : tr₀ ≤ tr) (e : E) :
    (newIndices tr₀ (tr.append e)).filterMap (f (tr.append e)) =
      (newIndices tr₀ tr).filterMap (f tr) ++ (f (tr.append e) tr.length).toList := by
  rw [newIndices_append hle, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  rw [list_filterMap_congr fun i hi => hinv tr e i (mem_newIndices_lt hi)]
  cases f (tr.append e) tr.length <;> rfl

theorem find?_congr {α : Type} {f g : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.find? f = l.find? g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.find?_cons, h x List.mem_cons_self]
    cases g x
    · exact find?_congr fun y hy => h y (List.mem_cons_of_mem _ hy)
    · rfl

theorem findSome?_congr {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.findSome?_cons, h x List.mem_cons_self]
    cases g x
    · exact findSome?_congr fun y hy => h y (List.mem_cons_of_mem _ hy)
    · rfl

theorem getEventAt_append_of_lt (Ev : Type) [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) {i : Nat} (hlt : i < tr.length) :
    (tr.append e).getEventAt Ev i = tr.getEventAt Ev i := by
  simp only [DY.Trace.getEventAt_eq_1, at?_append_of_lt tr e hlt]

theorem getEventAt_append_self (Ev : Type) [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).getEventAt Ev tr.length =
      ((DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (DY.ProtocolEvent.ExecEntryT Ev)).map (·.ev)) := by
  simp only [DY.Trace.getEventAt_eq_1, at?_append_self_proj]
  cases (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
    Option (DY.ProtocolEvent.ExecEntryT Ev)) <;> rfl

theorem getEventAt_append_self_same (Ev : Type) [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    (tr : ExecTrace) (ev : Ev) :
    (tr.append (DY.ProtocolEvent.ExecEntryT.mk ev)).getEventAt Ev tr.length = some ev := by
  simp only [DY.Trace.getEventAt_eq_1, at?_append_at tr _ rfl]

theorem getEventAt_append_self_none (Ev : Type) [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT Ev)) = none) :
    (tr.append e).getEventAt Ev tr.length = none := by
  rw [getEventAt_append_self, hnone]; rfl

theorem newRandoms_self (tr : ExecTrace) : newRandoms tr tr = [] := by
  unfold newRandoms; rw [newIndices_self]; rfl

theorem newRandoms_append_rnd {tr₀ tr : ExecTrace} (hle : tr₀ ≤ tr) (sz : Nat) :
    newRandoms tr₀ (tr.append (RndE sz)) = newRandoms tr₀ tr ++ [(randTerm tr.length sz, sz)] := by
  unfold newRandoms
  rw [filterMap_newIndices_append
    (fun t i => (t.at? i : Option DY.Random.ExecEntryT).map fun e => (randTerm i e.length, e.length))
    (fun t e i hi => by rw [at?_append_of_lt t e hi]) hle, at?_append_at tr (RndE sz) rfl]
  rfl

theorem newRandoms_append_non {E : Type} [ExecTraceTypes.Has E]
    {tr₀ tr : ExecTrace} (hle : tr₀ ≤ tr) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option DY.Random.ExecEntryT) = none) :
    newRandoms tr₀ (tr.append e) = newRandoms tr₀ tr := by
  unfold newRandoms
  rw [filterMap_newIndices_append
    (fun t i => (t.at? i : Option DY.Random.ExecEntryT).map fun e => (randTerm i e.length, e.length))
    (fun t e' i hi => by rw [at?_append_of_lt t e' hi]) hle, at?_append_self_proj, hnone]
  simp

private theorem pqExp_none_append_of_lt {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E} {i : Nat} (hlt : i < tr.length)
    (h : pqExposureAt tr i = none) : pqExposureAt (tr.append e) i = none := by
  unfold pqExposureAt at h ⊢; rw [getEventAt_append_of_lt PQXDHEvent tr e hlt]
  cases hge : tr.getEventAt PQXDHEvent i with
  | none => simp_all
  | some ev => cases ev <;> simp_all

private theorem trExp_none_append_of_lt {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E} {i : Nat} (hlt : i < tr.length)
    (h : trExposureAt tr i = none) : trExposureAt (tr.append e) i = none := by
  unfold trExposureAt at h ⊢; rw [getEventAt_append_of_lt TREvent tr e hlt]
  cases hge : tr.getEventAt TREvent i with
  | none => simp_all
  | some ev => cases ev <;> simp_all

theorem exposures_self (tr : ExecTrace) : exposures tr tr = [] := by
  unfold exposures; rw [newIndices_self]; rfl

theorem exposures_append_nil {E : Type} [ExecTraceTypes.Has E]
    {tr₀ tr : ExecTrace} (hle : tr₀ ≤ tr) (e : E)
    (hpre : exposures tr₀ tr = [])
    (hp : pqExposureAt (tr.append e) tr.length = none)
    (ht : trExposureAt (tr.append e) tr.length = none) :
    exposures tr₀ (tr.append e) = [] := by
  unfold exposures at hpre ⊢
  obtain ⟨hp0, ht0⟩ := List.append_eq_nil_iff.mp hpre
  rw [List.filterMap_eq_nil_iff] at hp0 ht0
  rw [List.append_eq_nil_iff, List.filterMap_eq_nil_iff, List.filterMap_eq_nil_iff,
      newIndices_append hle]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rcases List.mem_append.mp hi with h1 | h2
    · exact pqExp_none_append_of_lt (mem_newIndices_lt h1) (hp0 i h1)
    · rw [List.mem_singleton.mp h2]; exact hp
  · rcases List.mem_append.mp hi with h1 | h2
    · exact trExp_none_append_of_lt (mem_newIndices_lt h1) (ht0 i h1)
    · rw [List.mem_singleton.mp h2]; exact ht

theorem pqExp_at_self_non {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none) :
    pqExposureAt (tr.append e) tr.length = none := by
  unfold pqExposureAt; rw [getEventAt_append_self, hnone]; rfl

theorem trExp_at_self_non {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none) :
    trExposureAt (tr.append e) tr.length = none := by
  unfold trExposureAt; rw [getEventAt_append_self, hnone]; rfl

theorem pqExp_at_self_ev (tr : ExecTrace) (ev : PQXDHEvent)
    (h : (match ev with
      | .CompromisedIK .. | .CompromisedSPK .. | .CompromisedOPK .. | .CompromisedPQSPK .. => false
      | _ => true) = true) :
    pqExposureAt (tr.append (EvP ev)) tr.length = none := by
  unfold pqExposureAt
  rw [show EvP ev = DY.ProtocolEvent.ExecEntryT.mk ev from rfl, getEventAt_append_self_same]
  cases ev <;> simp_all

theorem trExp_at_self_ev (tr : ExecTrace) (ev : TREvent)
    (h : (match ev with
      | .ExposedRK .. | .ExposedDHs .. | .ExposedCKs .. | .ExposedCKr .. | .ExposedMK ..
      | .ExposedSpqr .. => false
      | _ => true) = true) :
    trExposureAt (tr.append (EvT ev)) tr.length = none := by
  unfold trExposureAt
  rw [show EvT ev = DY.ProtocolEvent.ExecEntryT.mk ev from rfl, getEventAt_append_self_same]
  cases ev <;> simp_all

theorem eventIdx_self (p : PQXDHEvent → Bool) (tr : ExecTrace) : eventIdx p tr tr = none := by
  unfold eventIdx; rw [newIndices_self]; rfl

theorem eventIdx_append {E : Type} [ExecTraceTypes.Has E] (p : PQXDHEvent → Bool)
    {tr₀ tr : ExecTrace} (hle : tr₀ ≤ tr) (e : E) :
    eventIdx p tr₀ (tr.append e) =
      (eventIdx p tr₀ tr).or
        (if (((tr.append e).getEventAt PQXDHEvent tr.length).map p).getD false
         then some tr.length else none) := by
  unfold eventIdx
  rw [newIndices_append hle, List.find?_append,
      find?_congr (fun i hi => by rw [getEventAt_append_of_lt _ tr e (mem_newIndices_lt hi)])]
  simp only [List.find?_singleton]

theorem eventIdx_append_non {E : Type} [ExecTraceTypes.Has E] (p : PQXDHEvent → Bool)
    {tr₀ tr : ExecTrace} (hle : tr₀ ≤ tr) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none) :
    eventIdx p tr₀ (tr.append e) = eventIdx p tr₀ tr := by
  rw [eventIdx_append p hle e, getEventAt_append_self_none _ _ _ hnone]; simp

theorem eventIdx_append_ev (p : PQXDHEvent → Bool)
    {tr₀ tr : ExecTrace} (hle : tr₀ ≤ tr) (ev : PQXDHEvent) :
    eventIdx p tr₀ (tr.append (EvP ev)) =
      (eventIdx p tr₀ tr).or (if p ev then some tr.length else none) := by
  rw [eventIdx_append p hle (EvP ev),
      show EvP ev = DY.ProtocolEvent.ExecEntryT.mk ev from rfl, getEventAt_append_self_same]; rfl

theorem receivedPlaintext_self (tr : ExecTrace) : receivedPlaintext tr tr = none := by
  unfold receivedPlaintext; rw [newIndices_self]; rfl

theorem receivedPlaintext_append {E : Type} [ExecTraceTypes.Has E]
    {tr₀ tr : ExecTrace} (hle : tr₀ ≤ tr) (e : E) :
    receivedPlaintext tr₀ (tr.append e) =
      (receivedPlaintext tr₀ tr).or
        (match (tr.append e).getEventAt TREvent tr.length with
         | some (.Received _ _ _ _ m) => some m | _ => none) := by
  unfold receivedPlaintext
  rw [newIndices_append hle, List.findSome?_append,
      findSome?_congr (fun i hi => by rw [getEventAt_append_of_lt _ tr e (mem_newIndices_lt hi)])]
  simp only [List.findSome?_cons, List.findSome?_nil]
  congr 1
  cases (tr.append e).getEventAt TREvent tr.length with
  | none => rfl
  | some ev => cases ev <;> rfl

theorem receivedPlaintext_append_non {E : Type} [ExecTraceTypes.Has E]
    {tr₀ tr : ExecTrace} (hle : tr₀ ≤ tr) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none) :
    receivedPlaintext tr₀ (tr.append e) = receivedPlaintext tr₀ tr := by
  rw [receivedPlaintext_append hle e, getEventAt_append_self_none _ _ _ hnone]; simp

theorem receivedPlaintext_append_ev {tr₀ tr : ExecTrace} (hle : tr₀ ≤ tr) (ev : TREvent) :
    receivedPlaintext tr₀ (tr.append (EvT ev)) =
      (receivedPlaintext tr₀ tr).or
        (match ev with | .Received _ _ _ _ m => some m | _ => none) := by
  rw [receivedPlaintext_append hle (EvT ev),
      show EvT ev = DY.ProtocolEvent.ExecEntryT.mk ev from rfl, getEventAt_append_self_same]
  cases ev <;> rfl

theorem forall_lt_append {E : Type} [ExecTraceTypes.Has E]
    (P : ExecTrace → Nat → Prop)
    (hinv : ∀ (tr : ExecTrace) (e : E) (i : Nat), i < tr.length → (P (tr.append e) i ↔ P tr i))
    {tr : ExecTrace} (e : E)
    (hpre : ∀ i < tr.length, P tr i) (hlast : P (tr.append e) tr.length) :
    ∀ i < (tr.append e).length, P (tr.append e) i := by
  intro i hi; rw [append_len] at hi
  by_cases hlt : i < tr.length
  · exact (hinv tr e i hlt).mpr (hpre i hlt)
  · have : i = tr.length := by omega
    subst this; exact hlast

theorem no_ev_peel (Ev : Type) [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (hpre : ∀ i < tr.length, tr.getEventAt Ev i = none)
    (hlast : (tr.append e).getEventAt Ev tr.length = none) :
    ∀ i < (tr.append e).length, (tr.append e).getEventAt Ev i = none :=
  forall_lt_append (fun t i => t.getEventAt Ev i = none)
    (fun t e' i hi => by rw [getEventAt_append_of_lt Ev t e' hi]) e hpre hlast

theorem no_ev_nil (Ev : Type) [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)] :
    ∀ i < (DY.Trace.nil : ExecTrace).length, (DY.Trace.nil : ExecTrace).getEventAt Ev i = none := by
  intro i hi; rw [DY.Trace.length_eq_1] at hi; omega

theorem no_rmk_peel (s : SessionInfo) {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (hpre : ∀ j < tr.length, ∀ seed pq n rIdx pIdx,
      tr.getEventAt TREvent j ≠ some (.MessageKey s .receiver seed pq n rIdx pIdx))
    (hlast : ∀ seed pq n rIdx pIdx,
      (tr.append e).getEventAt TREvent tr.length ≠ some (.MessageKey s .receiver seed pq n rIdx pIdx)) :
    ∀ j < (tr.append e).length, ∀ seed pq n rIdx pIdx,
      (tr.append e).getEventAt TREvent j ≠ some (.MessageKey s .receiver seed pq n rIdx pIdx) :=
  forall_lt_append
    (fun t j => ∀ seed pq n rIdx pIdx, t.getEventAt TREvent j ≠ some (.MessageKey s .receiver seed pq n rIdx pIdx))
    (fun t e' j hj => by simp only [getEventAt_append_of_lt TREvent t e' hj]) e hpre hlast

theorem no_rmk_peel_non (s : SessionInfo) {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none)
    (hpre : ∀ j < tr.length, ∀ seed pq n rIdx pIdx,
      tr.getEventAt TREvent j ≠ some (.MessageKey s .receiver seed pq n rIdx pIdx)) :
    ∀ j < (tr.append e).length, ∀ seed pq n rIdx pIdx,
      (tr.append e).getEventAt TREvent j ≠ some (.MessageKey s .receiver seed pq n rIdx pIdx) :=
  no_rmk_peel s hpre (fun _ _ _ _ _ => by rw [getEventAt_append_self, hnone]; exact nofun)

theorem no_hs_peel (s : SessionInfo) {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (hpre : ∀ j < tr.length, ∀ k, tr.getEventAt ComposedEvent j ≠ some (.HandshakeSession s k))
    (hlast : ∀ k, (tr.append e).getEventAt ComposedEvent tr.length ≠ some (.HandshakeSession s k)) :
    ∀ j < (tr.append e).length, ∀ k, (tr.append e).getEventAt ComposedEvent j ≠ some (.HandshakeSession s k) :=
  forall_lt_append (fun t j => ∀ k, t.getEventAt ComposedEvent j ≠ some (.HandshakeSession s k))
    (fun t e' j hj => by simp only [getEventAt_append_of_lt ComposedEvent t e' hj]) e hpre hlast

theorem no_hs_peel_non (s : SessionInfo) {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) = none)
    (hpre : ∀ j < tr.length, ∀ k, tr.getEventAt ComposedEvent j ≠ some (.HandshakeSession s k)) :
    ∀ j < (tr.append e).length, ∀ k, (tr.append e).getEventAt ComposedEvent j ≠ some (.HandshakeSession s k) :=
  no_hs_peel s hpre (fun _ => by rw [getEventAt_append_self, hnone]; exact nofun)

/-! ## 2. Generic `encTrGen` `stepView` Lemmas -/

local macro "peel_le" : tactic =>
  `(tactic| repeat (first | exact DY.Trace.le_refl _ | apply le_append_of_le | exact DY.Trace.append_le _ _))

local macro "close_exp" : tactic =>
  `(tactic| repeat (first
    | exact exposures_self _
    | refine exposures_append_nil (by peel_le) _ ?_
        (by first | exact pqExp_at_self_non _ _ rfl | exact pqExp_at_self_ev _ _ rfl)
        (by first | exact trExp_at_self_non _ _ rfl | exact trExp_at_self_ev _ _ rfl)))

theorem encTrGen_newRandoms (tr : ExecTrace) (me : Participant) (stH cl : Nat)
    (st : TRState) (pq : Bytes) :
    newRandoms tr (encTrGen tr me stH cl st pq) =
      [(randTerm tr.length 32, 32), (randTerm (tr.length + 1) cl, cl)] := by
  dsimp only [encTrGen]
  iterate 5 rw [newRandoms_append_non (by peel_le) _ rfl]
  rw [newRandoms_append_rnd (by peel_le), newRandoms_append_rnd (DY.Trace.le_refl tr), newRandoms_self]
  simp only [append_len, List.nil_append, List.cons_append]

theorem encTrGen_lastSent (tr : ExecTrace) (me : Participant) (stH cl : Nat)
    (st : TRState) (pq : Bytes) :
    lastSent tr (encTrGen tr me stH cl st pq) =
      some (encMsg st (rnd (tr.length + 1) cl) pq (rnd tr.length 32)) := by
  unfold lastSent; rw [encTrGen_length]
  simp only [show tr.length < tr.length + 7 by omega, ↓reduceIte,
    show tr.length + 7 - 1 = tr.length + 6 by omega, DY.Trace.getMessageSentAt_eq_1]
  have hat : ((encTrGen tr me stH cl st pq).at? (tr.length + 6) : Option DY.Network.ExecEntryT) =
      some (NetE (encMsg st (rnd (tr.length + 1) cl) pq (rnd tr.length 32))) := by
    dsimp only [encTrGen]; exact at?_append_at _ _ (by simp only [append_len])
  rw [hat]

theorem encTrGen_exposures (tr : ExecTrace) (me : Participant) (stH cl : Nat)
    (st : TRState) (pq : Bytes) :
    exposures tr (encTrGen tr me stH cl st pq) = [] := by
  dsimp only [encTrGen]; close_exp

def encSendList (wrapped : Bool) (ppk : Option (Bytes × Bytes)) (m : Bytes) : List VisEntry :=
  match wrapped, ppk with
  | true, some (ek, ct) => [⟨.send, [ek, ct, m], .preKeySend, none⟩]
  | false, none => [⟨.send, [m], .whisper, none⟩]
  | _, _ => []

theorem encTrGen_stepView_ok {tr : ExecTrace} {me : Participant} {stH cl pqH : Nat}
    {st : TRState} {pq : Bytes} {wrapped : Bool}
    (hok : (Step.messageEncrypt me stH cl pqH).ok tr = true)
    (hnext : (Step.messageEncrypt me stH cl pqH).next tr = encTrGen tr me stH cl st pq) :
    stepView (.messageEncrypt me stH cl pqH) tr wrapped =
      ⟨.pt, [randTerm tr.length 32], .single, none⟩ ::
      ((if cl != 0 then [rngEntry (randTerm (tr.length + 1) cl)] else []) ++
       encSendList wrapped (pendingPreKey tr stH)
         (encMsg st (rnd (tr.length + 1) cl) pq (rnd tr.length 32))) := by
  unfold stepView; simp only [hok, ↓reduceIte]
  rw [hnext, encTrGen_newRandoms, encTrGen_exposures, List.append_nil]
  unfold encDraws encSendEntry encSendList
  rw [encTrGen_lastSent]
  by_cases hcl : cl = 0 <;> simp [hcl, List.cons_append] <;>
    (rcases wrapped with _ | _ <;> rcases pendingPreKey tr stH with _ | ⟨_, _⟩ <;> rfl)

/-! ## 3. Honest Setup `t4` / `t5` Visibility & `pendingPreKey` Facts -/

theorem t5_def_eq :
    t5 = ((((((((t4.append (RndE 32)).append (RndE 32)).append (RndE 32)).append
      (NetE o1.ek)).append (NetE o1.ct)).append
      (EvP (.AliceDone "alice" "bob" o1.ikA o1.ikB o1.spk o1.pqpk o1.opk o1.ek o1.ct o1.keys))).append
      (EvT (.InitSession "alice" "bob" (dhPk dhsA) o1.spk))).append
      (EvC (.HandshakeSession (stA0.sessionInfo "alice") 27))).append
      (StT "alice" stA0) := by
  have hdhs : rnd (t4.length + 2) 32 = dhsA := by rw [t4_length]
  have h27 : t4.length + 5 = 27 := by rw [t4_length]
  dsimp only [t5, aliceTr, aliceTrOpt]; rw [hdhs, h27]; rfl

theorem t4_le_t5 : t4 ≤ t5 := aliceTrOpt_le ..

theorem t4_tr_eqs :
    t1 = registerIdentityTr DY.Trace.nil "alice" ∧
    t2 = registerIdentityTr t1 "bob" ∧
    t3 = genSignedPrekeyTr t2 "bob" ikB ∧
    t4 = genPQPrekeyTr t3 "bob" ikB :=
  let h := t4_entry_facts; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem t4_bundle_msgs :
    t4.getMessageSentAt 14 = some (dhPk spkB) ∧
    t4.getMessageSentAt 15 = some (DY.Signature.sign ikB spkNonce (encodeEC (dhPk spkB))) ∧
    t4.getMessageSentAt 20 = some (kemPk pqskB) ∧
    t4.getMessageSentAt 21 = some (DY.Signature.sign ikB pqNonce (encodeKEM (kemPk pqskB))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hs14, hs15, _, hp20, hp21⟩ := t4_entry_facts
  simp [DY.Trace.getMessageSentAt_eq_1, hs14, hs15, hp20, hp21]

theorem stepView_aliceStart_t4 (w : Bool)
    (hok0 : (Step.aliceStart "alice" "bob" 4 6 bh1).ok t4 = true)
    (hn0 : (Step.aliceStart "alice" "bob" 4 6 bh1).next t4 = t5) :
    stepView (.aliceStart "alice" "bob" 4 6 bh1) t4 w =
      ⟨.recv,
        [dhPk spkB, DY.Signature.sign ikB spkNonce (encodeEC (dhPk spkB)),
         kemPk pqskB, DY.Signature.sign ikB pqNonce (encodeKEM (kemPk pqskB))],
        .bundle, none⟩ ::
      rngEntry (randTerm 22 32) ::
      (kyberCoinEntries (randTerm 23 32) ++
        [{ rngEntry (randTerm 24 32) with anchor := some 27 }]) := by
  obtain ⟨hm14, hm15, hm20, hm21⟩ := t4_bundle_msgs
  have hnr : newRandoms t4 t5 =
      [(randTerm 22 32, 32), (randTerm 23 32, 32), (randTerm 24 32, 32)] := by
    rw [t5_def_eq]
    iterate 6 rw [newRandoms_append_non (by peel_le) _ rfl]
    iterate 3 rw [newRandoms_append_rnd (by peel_le)]
    rw [newRandoms_self]; simp only [append_len, t4_length, List.nil_append, List.cons_append]
  have hev : eventIdx isAliceDone t4 t5 = some 27 := by
    rw [t5_def_eq]
    iterate 3 rw [eventIdx_append_non isAliceDone (by peel_le) _ rfl]
    rw [eventIdx_append_ev isAliceDone (by peel_le)]
    iterate 5 rw [eventIdx_append_non isAliceDone (by peel_le) _ rfl]
    rw [eventIdx_self]; simp only [isAliceDone, ↓reduceIte, Option.none_or, append_len, t4_length]
  have hexp : exposures t4 t5 = [] := by rw [t5_def_eq]; close_exp
  unfold stepView aliceVis
  simp only [hok0, ↓reduceIte, hn0, hexp, List.append_nil, hnr, hev]
  dsimp only [bh1, Option.toList, List.append_nil, received, List.filterMap,
    DY.Libsignal.Composed.Refinement.aliceDraws]
  simp [hm14, hm15, hm20, hm21]

private theorem no_ev_t4 (Ev : Type) [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    (hnon_p : ∀ e : PQXDHEvent, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (EvP e) : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT Ev)) = none)
    (hnon_r : ∀ n, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (RndE n) : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT Ev)) = none)
    (hnon_s : ∀ p s, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (Symbolic.Proofs.Tests.Shared.Composed.Runs.StP p s) :
      ExecTrace.Entry) : Option (DY.ProtocolEvent.ExecEntryT Ev)) = none)
    (hnon_n : ∀ b, (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (NetE b) : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT Ev)) = none) :
    ∀ i < t4.length, t4.getEventAt Ev i = none := by
  obtain ⟨ht1, ht2, ht3, ht4⟩ := t4_tr_eqs
  repeat (first
    | exact no_ev_nil Ev
    | (rw [ht4]; dsimp only [genPQPrekeyTr]) | (rw [ht3]; dsimp only [genSignedPrekeyTr])
    | (rw [ht2]; dsimp only [registerIdentityTr]) | (rw [ht1]; dsimp only [registerIdentityTr])
    | refine no_ev_peel Ev ?_ (getEventAt_append_self_none Ev _ _
        (by first | apply hnon_p | apply hnon_r | apply hnon_s | apply hnon_n)))

theorem no_cev_t4_lt : ∀ i < t4.length, t4.getEventAt ComposedEvent i = none :=
  no_ev_t4 ComposedEvent (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

theorem no_trev_t4_lt : ∀ i < t4.length, t4.getEventAt TREvent i = none :=
  no_ev_t4 TREvent (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

local macro "peel_rmk " s:ident : tactic =>
  `(tactic| repeat (first
    | refine no_rmk_peel_non $s rfl ?_
    | refine no_rmk_peel $s ?_ (fun _ _ _ _ _ => by
        rw [show EvT _ = DY.ProtocolEvent.ExecEntryT.mk _ from rfl, getEventAt_append_self_same]; simp)))

theorem no_receiver_mk_encTrGen {tr : ExecTrace} {me : Participant} {stH cl : Nat}
    {st : TRState} {pq : Bytes} {s : SessionInfo}
    (h0 : ∀ j < tr.length, ∀ seed pq' n rIdx pIdx,
      tr.getEventAt TREvent j ≠ some (.MessageKey s .receiver seed pq' n rIdx pIdx)) :
    ∀ j < (encTrGen tr me stH cl st pq).length, ∀ seed pq' n rIdx pIdx,
      (encTrGen tr me stH cl st pq).getEventAt TREvent j ≠
        some (.MessageKey s .receiver seed pq' n rIdx pIdx) := by
  dsimp only [encTrGen]; peel_rmk s; exact h0

theorem no_receiver_mk_t5 (s : SessionInfo) :
    ∀ j < t5.length, ∀ seed pq' n rIdx pIdx,
      t5.getEventAt TREvent j ≠ some (.MessageKey s .receiver seed pq' n rIdx pIdx) := by
  rw [t5_def_eq]; peel_rmk s
  exact fun j hj _ _ _ _ _ => by rw [no_trev_t4_lt j hj]; exact nofun

private theorem no_cev_lt29 {tr : ExecTrace} (h5 : t5 ≤ tr) {i : Nat} (hi : i < 29) :
    tr.getEventAt ComposedEvent i = none := by
  rw [getEventAt_of_le ComposedEvent h5 (by rw [t5_length]; omega)]
  let tr7 := ((((((t4.append (RndE 32)).append (RndE 32)).append (RndE 32)).append
      (NetE o1.ek)).append (NetE o1.ct)).append
      (EvP (.AliceDone "alice" "bob" o1.ikA o1.ikB o1.spk o1.pqpk o1.opk o1.ek o1.ct o1.keys))).append
      (EvT (.InitSession "alice" "bob" (dhPk dhsA) o1.spk))
  have h29 : ∀ j < tr7.length, tr7.getEventAt ComposedEvent j = none := by
    dsimp only [tr7]
    iterate 7 refine no_ev_peel ComposedEvent ?_ (by rw [getEventAt_append_self]; rfl)
    exact no_cev_t4_lt
  have hle29 : tr7 ≤ t5 := by rw [t5_def_eq]; exact le_append_of_le (DY.Trace.append_le _ _) _
  rw [getEventAt_of_le ComposedEvent hle29 (by simp only [tr7, append_len, t4_length]; exact hi)]
  exact h29 i (by simp only [tr7, append_len, t4_length]; exact hi)

theorem findSome?_range_29 {tr : ExecTrace} {st : TRState}
    (h5 : t5 ≤ tr) (h29 : 29 < tr.length)
    (hsinfo : st.sessionInfo "alice" = stA0.sessionInfo "alice") :
    (DY.Libsignal.Composed.Refinement.sessionHandshakeEvents tr (st.sessionInfo "alice")).findSome?
      (fun
        | .AliceDone _ _ _ _ _ _ _ ek ct _ => some (ek, ct)
        | _ => none) = some (o1.ek, o1.ct) := by
  unfold DY.Libsignal.Composed.Refinement.sessionHandshakeEvents
  have hsplit : List.range tr.length =
      List.range 29 ++ (29 :: List.map (30 + ·) (List.range (tr.length - 30))) := by
    have h1 : List.range 30 = List.range 29 ++ [29] := List.range_succ
    have h2 : tr.length = 30 + (tr.length - 30) := by omega
    conv => lhs; rw [h2, List.range_add, h1, List.append_assoc]
    rfl
  rw [hsplit, List.filterMap_append, List.filterMap_cons,
      (List.filterMap_eq_nil_iff (l := List.range 29)).mpr
        (fun i hi => by rw [no_cev_lt29 h5 (List.mem_range.mp hi)]),
      List.nil_append]
  have hhs : tr.getEventAt ComposedEvent 29 =
      some (.HandshakeSession (stA0.sessionInfo "alice") 27) := by
    have hat : t5.at? 29 = some (EvC (.HandshakeSession (stA0.sessionInfo "alice") 27)) := by
      rw [t5_def_eq]
      exact at?_mono (DY.Trace.append_le _ _)
        (at?_append_at _ _ (by simp only [append_len, t4_length]))
    have hat' := at?_mono h5 hat
    simp [DY.Trace.getEventAt_eq_1, hat', EvC]
  have had : tr.getEventAt PQXDHEvent 27 =
      some (.AliceDone "alice" "bob" o1.ikA o1.ikB o1.spk o1.pqpk o1.opk o1.ek o1.ct o1.keys) := by
    have hat : t5.at? 27 =
        some (EvP (.AliceDone "alice" "bob" o1.ikA o1.ikB o1.spk o1.pqpk o1.opk o1.ek o1.ct o1.keys)) := by
      rw [t5_def_eq]
      exact at?_mono (le_append_of_le (le_append_of_le (DY.Trace.append_le _ _) _) _)
        (at?_append_at _ _ (by simp only [append_len, t4_length]))
    have hat' := at?_mono h5 hat
    simp [DY.Trace.getEventAt_eq_1, hat', EvP]
  simp only [hhs, hsinfo, ↓reduceIte, had, List.findSome?_cons]

theorem pendingPreKey_t5_eq : pendingPreKey t5 30 = some (o1.ek, o1.ct) := by
  have hat : t5.at? 30 = some (StT "alice" stA0) := by
    rw [t5_def_eq]; exact at?_append_at _ _ (by simp only [append_len, t4_length])
  have hdec : sessionHasDecrypted t5 (stA0.sessionInfo "alice") 30 = false := by
    unfold sessionHasDecrypted; simp only [List.any_eq_false, Bool.not_eq_true]
    intro j hj
    have hj' : j < t5.length := by rw [t5_length]; exact Nat.lt_trans (List.mem_range.mp hj) (by decide)
    split
    · next s' _ _ _ _ _ hget =>
      by_cases heq : s' = stA0.sessionInfo "alice"
      · subst heq; exact absurd hget (no_receiver_mk_t5 _ j hj' _ _ _ _ _)
      · exact decide_eq_false heq
    · rfl
  unfold pendingPreKey DY.ExecTrace.getLocalStateAt
  rw [hat]; dsimp only [StT, Option.map, Option.bind]
  simp only [hdec, Bool.false_eq_true, ↓reduceIte]
  exact findSome?_range_29 (DY.Trace.le_refl t5) (by rw [t5_length]; decide) rfl

end Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanVisKit
