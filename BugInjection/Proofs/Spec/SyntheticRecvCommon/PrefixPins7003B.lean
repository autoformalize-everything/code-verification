/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003
import DY.Trace.Basic
import DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# Trace Preservation Helpers Across `aliceTr`/`encTrCl` and `bobTr0` Definition for Seed 7003

Provides trace preservation lemmas across `aliceTr` and `encTrCl`, plus the `bobTr0` trace shape
constructor for step 2 (`bobStart`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003B

open DY
open scoped DY.Libsignal.Composed
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent HandshakeKeys)
open DY.Libsignal.TripleRatchet (TRState TRSignalMsg RecvChain)
open DY.Libsignal.Composed.Refinement (randTerm bobDoneBaseKeys)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (RndE NetE EvP EvT EvC StT aliceTr aliceTrOpt bobOut)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003
  (encTrCl if_neg' length_append_eq at?_append_same_eq at?_append_other_eq at?_ge_length_eq)

private theorem range_split_le {a b : Nat} (h : a ≤ b) :
    List.range b = List.range a ++ List.range' a (b - a) := by
  induction h with
  | refl => simp
  | @step m hm ih =>
    have hle : a ≤ m := hm
    have hsub : m + 1 - a = (m - a) + 1 := by omega
    rw [List.range_succ, ih, hsub, List.range'_concat, List.append_assoc, Nat.one_mul,
      Nat.add_sub_cancel' hle]

theorem aliceTr_bobDone_eq (tr : ExecTrace) (a b : Participant) (ikA ikB spk pqpk : DY.Bytes) :
    bobDoneBaseKeys (aliceTr tr a b ikA ikB spk pqpk) = bobDoneBaseKeys tr := by
  unfold bobDoneBaseKeys
  set tr' := aliceTr tr a b ikA ikB spk pqpk
  have hlen : tr'.length = tr.length + 9 := by
    simp only [tr', aliceTrOpt, length_append_eq, Nat.add_assoc]
  let f : Nat → Option DY.Bytes := fun i =>
    match tr'.getEventAt PQXDHEvent i with
    | some (.BobDone _ _ _ _ _ _ _ ek _ _) => some ek
    | _ => none
  change (List.range tr'.length).filterMap f = _
  rw [range_split_le (by omega : tr.length ≤ tr'.length), List.filterMap_append]
  have htail : (List.range' tr.length (tr'.length - tr.length)).filterMap f = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro i hi; rw [List.mem_range'_1] at hi
    dsimp only [f, tr', aliceTr, aliceTrOpt]
    rw [DY.Trace.getEventAt_eq_1]
    repeat first
      | rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl]
      | rw [at?_append_same_eq (fun _ => rfl)]
    simp only [length_append_eq, Nat.add_assoc]
    by_cases h5 : i = tr.length + 5
    · subst h5; simp
    · rw [if_neg' h5, at?_ge_length_eq tr (by omega)]
  rw [htail, List.append_nil]
  refine List.filterMap_congr fun i hi => ?_
  rw [List.mem_range] at hi
  dsimp only [f, tr', aliceTr, aliceTrOpt]
  rw [DY.Trace.getEventAt_eq_1, DY.Trace.getEventAt_eq_1]
  repeat first
    | rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl]
    | rw [at?_append_same_eq (fun _ => rfl),
        if_neg' (by simp [Nat.add_assoc]; omega)]
  rfl

theorem encTrCl_bobDone_eq (tr : ExecTrace) (me : Participant) (stH : Nat)
    (st : TRState) (cl : Nat) :
    bobDoneBaseKeys (encTrCl tr me stH st cl) = bobDoneBaseKeys tr := by
  unfold bobDoneBaseKeys
  set tr' := encTrCl tr me stH st cl
  have hlen : tr'.length = tr.length + 7 := by
    simp only [tr', encTrCl, length_append_eq, Nat.add_assoc]
  let f : Nat → Option DY.Bytes := fun i =>
    match tr'.getEventAt PQXDHEvent i with
    | some (.BobDone _ _ _ _ _ _ _ ek _ _) => some ek
    | _ => none
  change (List.range tr'.length).filterMap f = _
  rw [range_split_le (by omega : tr.length ≤ tr'.length), List.filterMap_append]
  have htail : (List.range' tr.length (tr'.length - tr.length)).filterMap f = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro i hi; rw [List.mem_range'_1] at hi
    dsimp only [f, tr', encTrCl]
    rw [DY.Trace.getEventAt_eq_1]
    repeat rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl]
    rw [at?_ge_length_eq tr (by omega)]
  rw [htail, List.append_nil]
  refine List.filterMap_congr fun i hi => ?_
  dsimp only [f, tr', encTrCl]
  rw [DY.Trace.getEventAt_eq_1, DY.Trace.getEventAt_eq_1]
  repeat rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl]
  rfl

theorem aliceTr_pqxdhState_eq (tr : ExecTrace) (a b : Participant)
    (ikA ikB spk pqpk : DY.Bytes) (i : Nat) :
    ((aliceTr tr a b ikA ikB spk pqpk).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = tr.at? i := by
  unfold aliceTr aliceTrOpt
  repeat rw [at?_append_other_eq (E₂ := DY.PersistentGlobalState.State.ExecEntryT
    (DY.PersistentLocalState.LocalState PQXDHState)) rfl]

theorem encTrCl_pqxdhState_eq (tr : ExecTrace) (me : Participant) (stH : Nat)
    (st : TRState) (cl i : Nat) :
    ((encTrCl tr me stH st cl).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = tr.at? i := by
  unfold encTrCl
  repeat rw [at?_append_other_eq (E₂ := DY.PersistentGlobalState.State.ExecEntryT
    (DY.PersistentLocalState.LocalState PQXDHState)) rfl]

theorem encTrCl_pqxdhEvent_eq (tr : ExecTrace) (me : Participant) (stH : Nat)
    (st : TRState) (cl i : Nat) :
    ((encTrCl tr me stH st cl).at? i :
      Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = tr.at? i := by
  unfold encTrCl
  repeat rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl]

def bobTr0 (tr : ExecTrace) (ek ct : DY.Bytes) (keys : HandshakeKeys)
    (msg : TRSignalMsg) (seed pq m key : DY.Bytes) (st' stOut : TRState)
    (c : RecvChain) : ExecTrace :=
  let o := bobOut (randTerm 5 32) (randTerm 10 32) (randTerm 16 64)
    (DY.DiffieHellman.dhPk (randTerm 0 32)) ek ct keys
  let tr1 := (tr.append (RndE 32)).append (NetE key)
  let tr5 := (((tr1.append
      (EvP (.BobDone "bob" "alice" o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys))).append
      (EvT (.DHRatchet "bob" st'.peer msg.ratchetKey (DY.DiffieHellman.dhPk st'.dhs)))).append
      (EvT (.HonestDH (st'.sessionInfo "bob") st'.dhs (st'.rIdx - 2)))).append
      (EvC (.HandshakeSession (st'.sessionInfo "bob") tr1.length))
  (((tr5.append (EvT (.Received "bob" st'.peer msg.ratchetKey 0 m))).append
    (EvT (.MessageKey (st'.sessionInfo "bob") .receiver seed pq 0 c.rIdx (tr5.length + 2)))).append
    (StT "bob" stOut))

end Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003B
