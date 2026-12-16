/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003B
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.UA.XlateSteps
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# Trace State Lookup, `NoSkippedKeys`, and `messageDecryptSkipped` Refutation for Seed 7003

Provides shared trace-state preservation lemmas across `b1_setupTr4`, invisible `runSteps`,
`aliceTr`, `encTrCl`, and `bobTr0`, plus `NoSkippedKeys` refutation for `messageDecryptSkipped`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceState7003

open DY
open scoped DY.Libsignal.Composed
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys)
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg RecvChain)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement
open Symbolic.Swarm.CREF (b1_setupTr4)
open Symbolic.Proofs.Swarm.UA.XlateSteps (stepIn_ok)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (rnd EvP EvT EvC StT aliceOut aliceSt aliceTr aliceTrOpt encSt)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Gamma7003
  (runSteps_invisible_getEventAt_tr)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003
  (encTrCl if_neg' length_append_eq at?_append_same_eq at?_append_other_eq
   bind_some_inv isSome_iff_exists getEntry_some_inv getLocalState_tr_some_inv
   receiveSignalMsg_some_inv setupTr4_trEvent_none)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003B (bobTr0)

/-! ## 1. `bobDoneBaseKeys` Membership After `bobTr0` -/

theorem bobTr0_bobDone_mem (tr : ExecTrace) (ek ct : DY.Bytes) (keys : HandshakeKeys)
    (msg : TRSignalMsg) (seed pq m key : DY.Bytes) (st' stOut : TRState) (c : RecvChain) :
    ek ∈ bobDoneBaseKeys (bobTr0 tr ek ct keys msg seed pq m key st' stOut c) := by
  unfold bobDoneBaseKeys
  set tr' := bobTr0 tr ek ct keys msg seed pq m key st' stOut c
  rw [List.mem_filterMap]
  refine ⟨tr.length + 2, ?_, ?_⟩
  · rw [List.mem_range]
    simp only [tr', bobTr0, length_append_eq, Nat.add_assoc]
    omega
  · rw [DY.Trace.getEventAt_eq_1]
    dsimp only [tr', bobTr0]
    repeat first
      | rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl]
      | rw [at?_append_same_eq (fun _ => rfl)]
    simp only [length_append_eq, Nat.add_assoc, ↓reduceIte]
    rfl

/-! ## 2. `NoSkippedKeys` Invariant Across Setup and Honest Steps -/

def NoSkippedKeys (tr : ExecTrace) : Prop :=
  ∀ i s pk n seed rIdx child,
    tr.getEventAt TREvent i ≠ some (.SkippedKeyStored s pk n seed rIdx child)

theorem noSkippedKeys_setupTr4 : NoSkippedKeys (b1_setupTr4 "alice" "bob") := by
  intro i s pk n seed rIdx child
  rw [DY.Trace.getEventAt_eq_1, setupTr4_trEvent_none]
  simp

theorem noSkippedKeys_runSteps_invisible {pre : List Step} {tr : ExecTrace}
    (hinv : ∀ x ∈ pre, x.cls = .invisible) (hno : NoSkippedKeys tr) :
    NoSkippedKeys (runSteps pre tr) := by
  intro i s pk n seed rIdx child
  rw [runSteps_invisible_getEventAt_tr hinv]
  exact hno i s pk n seed rIdx child

theorem noSkippedKeys_aliceTr {tr : ExecTrace} {a b : Participant}
    {ikA ikB spk pqpk : DY.Bytes} (hno : NoSkippedKeys tr) :
    NoSkippedKeys (aliceTr tr a b ikA ikB spk pqpk) := by
  intro i s pk n seed rIdx child
  have h1 := hno i s pk n seed rIdx child
  rw [DY.Trace.getEventAt_eq_1] at h1 ⊢
  dsimp only [aliceTr, aliceTrOpt]
  repeat first
    | rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT TREvent) rfl]
    | rw [at?_append_same_eq (fun _ => rfl)]
  simp only [length_append_eq, Nat.add_assoc]
  by_cases h6 : i = tr.length + 6
  · subst h6; simp [EvT]
  · rw [if_neg' h6]; exact h1

theorem noSkippedKeys_encTrCl {tr : ExecTrace} {me : Participant} {stH : Nat}
    {st : TRState} {cl : Nat} (hno : NoSkippedKeys tr) :
    NoSkippedKeys (encTrCl tr me stH st cl) := by
  intro i s pk n seed rIdx child
  have h1 := hno i s pk n seed rIdx child
  rw [DY.Trace.getEventAt_eq_1] at h1 ⊢
  dsimp only [encTrCl]
  repeat first
    | rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT TREvent) rfl]
    | rw [at?_append_same_eq (fun _ => rfl)]
  simp only [length_append_eq, Nat.add_assoc]
  by_cases h4 : i = tr.length + 4
  · subst h4; simp [EvT]
  · rw [if_neg' h4]
    by_cases h3 : i = tr.length + 3
    · subst h3; simp [EvT]
    · rw [if_neg' h3]; exact h1

theorem noSkippedKeys_bobTr0 {tr : ExecTrace} {ek ct : DY.Bytes} {keys : HandshakeKeys}
    {msg : TRSignalMsg} {seed pq m key : DY.Bytes} {st' stOut : TRState} {c : RecvChain}
    (hno : NoSkippedKeys tr) :
    NoSkippedKeys (bobTr0 tr ek ct keys msg seed pq m key st' stOut c) := by
  intro i s pk n seed' rIdx child
  have h1 := hno i s pk n seed' rIdx child
  rw [DY.Trace.getEventAt_eq_1] at h1 ⊢
  dsimp only [bobTr0]
  repeat first
    | rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT TREvent) rfl]
    | rw [at?_append_same_eq (fun _ => rfl)]
  simp only [length_append_eq, Nat.add_assoc]
  by_cases h7 : i = tr.length + 7
  · subst h7; simp [EvT]
  · rw [if_neg' h7]
    by_cases h6 : i = tr.length + 6
    · subst h6; simp [EvT]
    · rw [if_neg' h6]
      by_cases h4 : i = tr.length + 4
      · subst h4; simp [EvT]
      · rw [if_neg' h4]
        by_cases h3 : i = tr.length + 3
        · subst h3; simp [EvT]
        · rw [if_neg' h3]; exact h1

/-! ## 3. `TRState`, `PQXDHEvent`, and `ComposedEvent` Lookup Helpers -/

theorem aliceTr_trState_eq (tr : ExecTrace) (a b : Participant)
    (ikA ikB spk pqpk : DY.Bytes) (i : Nat) :
    ((aliceTr tr a b ikA ikB spk pqpk).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) =
    if i = tr.length + 8 then
      some (StT a (aliceSt b (aliceOut tr ikA ikB spk pqpk) (rnd (tr.length + 2) 32)))
    else tr.at? i := by
  unfold aliceTr aliceTrOpt
  rw [at?_append_same_eq (fun _ => rfl)]
  simp only [length_append_eq, Nat.add_assoc]
  split
  · rfl
  · repeat rw [at?_append_other_eq (E₂ := DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState TRState)) rfl]

theorem encTrCl_trState_eq (tr : ExecTrace) (me : Participant) (stH : Nat)
    (st : TRState) (cl i : Nat) :
    ((encTrCl tr me stH st cl).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) =
    if i = tr.length + 5 then
      some (StT me (encSt st (randTerm (tr.length + 1) cl)))
    else tr.at? i := by
  unfold encTrCl
  rw [at?_append_other_eq (E₂ := DY.PersistentGlobalState.State.ExecEntryT
    (DY.PersistentLocalState.LocalState TRState)) rfl,
    at?_append_same_eq (fun _ => rfl)]
  simp only [length_append_eq, Nat.add_assoc]
  split
  · rfl
  · repeat rw [at?_append_other_eq (E₂ := DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState TRState)) rfl]

theorem bobTr0_trState_eq (tr : ExecTrace) (ek ct : DY.Bytes) (keys : HandshakeKeys)
    (msg : TRSignalMsg) (seed pq m key : DY.Bytes) (st' stOut : TRState)
    (c : RecvChain) (i : Nat) :
    ((bobTr0 tr ek ct keys msg seed pq m key st' stOut c).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) =
    if i = tr.length + 8 then some (StT "bob" stOut) else tr.at? i := by
  unfold bobTr0
  rw [at?_append_same_eq (fun _ => rfl)]
  simp only [length_append_eq, Nat.add_assoc]
  split
  · rfl
  · repeat rw [at?_append_other_eq (E₂ := DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState TRState)) rfl]

theorem aliceTr_pqxdhEvent_eq (tr : ExecTrace) (a b : Participant)
    (ikA ikB spk pqpk : DY.Bytes) (i : Nat) :
    ((aliceTr tr a b ikA ikB spk pqpk).at? i :
      Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
    if i = tr.length + 5 then
      let o := aliceOut tr ikA ikB spk pqpk
      some (EvP (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys))
    else tr.at? i := by
  unfold aliceTr aliceTrOpt
  rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl,
      at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl,
      at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl,
      at?_append_same_eq (fun _ => rfl)]
  simp only [length_append_eq, Nat.add_assoc]
  split
  · rfl
  · repeat rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT PQXDHEvent) rfl]

theorem aliceTr_compEvent_eq (tr : ExecTrace) (a b : Participant)
    (ikA ikB spk pqpk : DY.Bytes) (i : Nat) :
    ((aliceTr tr a b ikA ikB spk pqpk).at? i :
      Option (DY.ProtocolEvent.ExecEntryT ComposedEvent)) =
    if i = tr.length + 7 then
      let o := aliceOut tr ikA ikB spk pqpk
      some (EvC (.HandshakeSession
        ((aliceSt b o (rnd (tr.length + 2) 32)).sessionInfo a) (tr.length + 5)))
    else tr.at? i := by
  unfold aliceTr aliceTrOpt
  rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT ComposedEvent) rfl,
      at?_append_same_eq (fun _ => rfl)]
  simp only [length_append_eq, Nat.add_assoc]
  split
  · rfl
  · repeat rw [at?_append_other_eq (E₂ := DY.ProtocolEvent.ExecEntryT ComposedEvent) rfl]

/-! ## 4. Refutation of `messageDecryptSkipped` Under `NoSkippedKeys` -/

theorem not_messageDecryptSkipped_of_noSkippedKeys {tr : ExecTrace}
    {me : Participant} {stH msgH skH pqH : Nat} {idx : UInt32}
    (hno : NoSkippedKeys tr)
    (hok : (Step.messageDecryptSkipped me stH msgH skH pqH idx).ok tr = true) : False := by
  have hok' :
      ((DY.Libsignal.TripleRatchet.messageDecryptSkipped me stH msgH skH pqH idx).run tr).1.isSome =
        true := by
    dsimp only [Step.ok, Step.toInput] at hok; erw [stepIn_ok] at hok; exact hok
  obtain ⟨_, hrun⟩ := isSome_iff_exists.mp hok'
  unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped at hrun
  obtain ⟨_, tr₁, hst, htr₁, hr1, _⟩ := bind_some_inv hrun
  obtain ⟨_, htr₁'⟩ := getLocalState_tr_some_inv hst; rw [htr₁'] at htr₁; subst tr₁
  obtain ⟨_, tr₂, hmsg, htr₂, hr2, _⟩ := bind_some_inv hr1
  obtain ⟨_, _, _, _, htr₂'⟩ := receiveSignalMsg_some_inv hmsg; rw [htr₂'] at htr₂; subst tr₂
  obtain ⟨⟨ev⟩, tr₃, he, htr₃, hr3, _⟩ := bind_some_inv hr2
  obtain ⟨hat_sk, htr₃'⟩ := getEntry_some_inv he; rw [htr₃'] at htr₃; subst tr₃
  cases ev with
  | SkippedKeyStored s pk n seed rIdx child =>
    have hget : tr.getEventAt TREvent skH = some (.SkippedKeyStored s pk n seed rIdx child) := by
      rw [DY.Trace.getEventAt_eq_1, hat_sk]
    exact hno skH s pk n seed rIdx child hget
  | _ => simp [Traceful.run_failure] at hr3

end Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceState7003
