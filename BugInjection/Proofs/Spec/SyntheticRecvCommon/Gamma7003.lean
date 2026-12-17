/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvCommon.TraceEvents7003
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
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
# Invisible-Step Preservation and Protobuf Field-Extraction Helpers for Seed 7003

Provides:
1. Preservation of states, protocol events, and `bobDoneBaseKeys` across invisible (`Step.network`)
   prefixes.
2. Protobuf field-extraction injectivity (`preKeyWire_msg_inj`, `preKeyWire_msg_inj_7003`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Gamma7003

open CryptoVerification.LibsignalProtoCodec (encodeVarint encodeVarintAux encodeBytesField)
open DY
open scoped DY.Libsignal.Composed
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent)
open DY.Libsignal.PQXDH.Refinement (PreKeyProto)
open DY.Libsignal.TripleRatchet (TRState TREvent)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement
open Symbolic.Swarm.COMPOSED.CompTrace (NetE at?_append_of_lt)
open Symbolic.Proofs.Swarm.UA.XlateSteps (stepIn_next invisible_eq_network)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CompI7003 (compPubOfIdx)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003 (kyberCt0Bytes)

/-! ## 1. Invisible (`Step.network`) Prefix Preservation -/

theorem step_network_next (msg : DY.Bytes) (tr : ExecTrace) :
    (Step.network msg).next tr = tr.append (NetE msg) := by
  rw [show (Step.network msg).next tr =
      ((DY.Network.sendMessage msg).run tr).2.val from
    stepIn_next DY.Network.reachability msg tr]
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1]
  rw [Traceful.run_mk]

theorem runSteps_invisible_eq_append_nets {pre : List Step}
    (hinv : ∀ x ∈ pre, x.cls = .invisible) (tr : ExecTrace) :
    ∃ msgs : List DY.Bytes,
      runSteps pre tr = msgs.foldl (fun t m => t.append (NetE m)) tr := by
  induction pre generalizing tr with
  | nil => exact ⟨[], rfl⟩
  | cons s ss ih =>
    obtain ⟨m, rfl⟩ := invisible_eq_network (hinv s List.mem_cons_self)
    obtain ⟨ms, hms⟩ := ih
      (fun x hx => hinv x (List.mem_cons_of_mem _ hx)) ((Step.network m).next tr)
    refine ⟨m :: ms, ?_⟩
    dsimp only [runSteps, List.foldl_cons]
    rw [hms, step_network_next]

private theorem append_net_at?_nonNet {E : Type} [ExecTraceTypes.Has E]
    (hnone : ∀ (m : DY.Bytes),
      (TraceEntryHas.proj (TraceEntryHas.inj (NetE m) : ExecTrace.Entry) : Option E) = none)
    (tr : ExecTrace) (m : DY.Bytes) (i : Nat) :
    ((tr.append (NetE m)).at? i : Option E) = (tr.at? i : Option E) := by
  by_cases hi : i < tr.length
  · exact at?_append_of_lt tr (NetE m) hi
  · by_cases heq : i = tr.length
    · subst heq
      have hlt : tr.length < (tr.append (NetE m)).length := by
        simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      have hnlt : ¬ tr.length < tr.length := Nat.lt_irrefl _
      simp only [DY.Trace.at?, hlt, hnlt, ↓reduceDIte]
      simp only [DY.Trace.append_eq_1, DY.Trace.at_eq_2, ↓reduceDIte]
      exact hnone m
    · have hnlt1 : ¬ i < (tr.append (NetE m)).length := by
        simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
        omega
      simp only [DY.Trace.at?, hnlt1, hi, ↓reduceDIte]

theorem runSteps_invisible_at?_nonNet {E : Type} [ExecTraceTypes.Has E]
    (hnone : ∀ (m : DY.Bytes),
      (TraceEntryHas.proj (TraceEntryHas.inj (NetE m) : ExecTrace.Entry) : Option E) = none)
    {pre : List Step} (hinv : ∀ x ∈ pre, x.cls = .invisible) (tr : ExecTrace) (i : Nat) :
    ((runSteps pre tr).at? i : Option E) = (tr.at? i : Option E) := by
  obtain ⟨msgs, hfold⟩ := runSteps_invisible_eq_append_nets hinv tr
  rw [hfold]; clear hfold
  induction msgs generalizing tr with
  | nil => rfl
  | cons m ms ih =>
    rw [List.foldl_cons, ih, append_net_at?_nonNet hnone]

theorem runSteps_invisible_at?_trState {pre : List Step}
    (hinv : ∀ x ∈ pre, x.cls = .invisible) (tr : ExecTrace) (i : Nat) :
    ((runSteps pre tr).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState TRState))) = tr.at? i :=
  runSteps_invisible_at?_nonNet (fun _ => rfl) hinv tr i

theorem runSteps_invisible_at?_pqxdhState {pre : List Step}
    (hinv : ∀ x ∈ pre, x.cls = .invisible) (tr : ExecTrace) (i : Nat) :
    ((runSteps pre tr).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = tr.at? i :=
  runSteps_invisible_at?_nonNet (fun _ => rfl) hinv tr i

theorem runSteps_invisible_getEventAt_pqxdh {pre : List Step}
    (hinv : ∀ x ∈ pre, x.cls = .invisible) (tr : ExecTrace) (i : Nat) :
    (runSteps pre tr).getEventAt PQXDHEvent i = tr.getEventAt PQXDHEvent i := by
  rw [DY.Trace.getEventAt_eq_1, DY.Trace.getEventAt_eq_1,
    runSteps_invisible_at?_nonNet (fun _ => rfl) hinv]

theorem runSteps_invisible_getEventAt_tr {pre : List Step}
    (hinv : ∀ x ∈ pre, x.cls = .invisible) (tr : ExecTrace) (i : Nat) :
    (runSteps pre tr).getEventAt TREvent i = tr.getEventAt TREvent i := by
  rw [DY.Trace.getEventAt_eq_1, DY.Trace.getEventAt_eq_1,
    runSteps_invisible_at?_nonNet (fun _ => rfl) hinv]

theorem runSteps_invisible_getEventAt_comp {pre : List Step}
    (hinv : ∀ x ∈ pre, x.cls = .invisible) (tr : ExecTrace) (i : Nat) :
    (runSteps pre tr).getEventAt ComposedEvent i = tr.getEventAt ComposedEvent i := by
  rw [DY.Trace.getEventAt_eq_1, DY.Trace.getEventAt_eq_1,
    runSteps_invisible_at?_nonNet (fun _ => rfl) hinv]

theorem runSteps_invisible_length_le {pre : List Step}
    (hinv : ∀ x ∈ pre, x.cls = .invisible) (tr : ExecTrace) :
    tr.length ≤ (runSteps pre tr).length := by
  obtain ⟨msgs, hfold⟩ := runSteps_invisible_eq_append_nets hinv tr
  rw [hfold]; clear hfold
  induction msgs generalizing tr with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    rw [List.foldl_cons]
    refine Nat.le_trans ?_ (ih _)
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem range_split_le {a b : Nat} (h : a ≤ b) :
    List.range b = List.range a ++ List.range' a (b - a) := by
  induction h with
  | refl => simp
  | @step m hm ih =>
    have hle : a ≤ m := hm
    have hsub : m + 1 - a = (m - a) + 1 := by omega
    rw [List.range_succ, ih, hsub, List.range'_concat, List.append_assoc, Nat.one_mul,
      Nat.add_sub_cancel' hle]

theorem runSteps_invisible_bobDoneBaseKeys {pre : List Step}
    (hinv : ∀ x ∈ pre, x.cls = .invisible) (tr : ExecTrace) :
    bobDoneBaseKeys (runSteps pre tr) = bobDoneBaseKeys tr := by
  unfold bobDoneBaseKeys
  have hle := runSteps_invisible_length_le hinv tr
  let f : Nat → Option DY.Bytes := fun i =>
    match (runSteps pre tr).getEventAt PQXDHEvent i with
    | some (.BobDone _ _ _ _ _ _ _ ek _ _) => some ek
    | _ => none
  change (List.range (runSteps pre tr).length).filterMap f = _
  rw [range_split_le hle, List.filterMap_append]
  have htail : (List.range' tr.length ((runSteps pre tr).length - tr.length)).filterMap f = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro i hi
    rw [List.mem_range'_1] at hi
    dsimp only [f]
    rw [runSteps_invisible_getEventAt_pqxdh hinv, DY.Trace.getEventAt_eq_1]
    have hnlt : ¬ i < tr.length := by omega
    have hnone : (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none := by
      simp [DY.Trace.at?, hnlt]
    rw [hnone]
  rw [htail, List.append_nil]
  refine List.filterMap_congr fun i _ => ?_
  dsimp only [f]
  rw [runSteps_invisible_getEventAt_pqxdh hinv]
  rfl

/-! ## 2. Protobuf Field-Extraction Helpers -/

private theorem encodeVarint_pos (v : BitVec 64) : 1 ≤ (encodeVarint v).length := by
  cases h : encodeVarint v with
  | nil => unfold encodeVarint encodeVarintAux at h; split at h <;> cases h
  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

theorem preKeyWire_msg_inj {pkId : Option (BitVec 32)} {spkId kpkId regId : BitVec 32}
    {ik ek ct msg w : HwBytes} (hw : w.length = 159)
    (heq : preKeyWire pkId spkId kpkId regId ik ek ct msg =
      preKeyWire pkId spkId kpkId regId ik ek ct w) :
    msg = w := by
  unfold preKeyWire PreKeyProto.encode at heq
  have heq0 := (List.cons.inj (List.cons.inj heq).2).2
  have h1 := List.append_cancel_right (List.append_cancel_right
    (List.append_cancel_right (List.append_cancel_right heq0)))
  simp only [List.append_assoc] at h1
  have h2 := List.append_cancel_left (List.append_cancel_left (List.append_cancel_left h1))
  unfold encodeBytesField at h2
  dsimp only at h2
  simp only [List.append_assoc] at h2
  have h3 := List.append_cancel_left h2
  have hlen := congrArg List.length h3
  simp only [List.length_append, hw] at hlen
  have h159 : (encodeVarint (BitVec.ofNat 64 159)).length = 2 := by decide
  rw [h159] at hlen
  have hpos := encodeVarint_pos (BitVec.ofNat 64 msg.length)
  have hlt : msg.length < 161 := by omega
  have hmlen : msg.length = 159 := by
    have hmem : msg.length ∈ List.range 161 := List.mem_range.mpr hlt
    have hall : ∀ k ∈ List.range 161,
        (encodeVarint (BitVec.ofNat 64 k)).length + k = 161 → k = 159 := by decide
    exact hall msg.length hmem (by omega)
  rw [hmlen, ← hw] at h3
  exact List.append_cancel_left h3

theorem preKeyWire_msg_inj_7003 {msg w : HwBytes} (hw : w.length = 159)
    (heq : preKeyWire none 7 9 1111 (ecKey (compPubOfIdx 0)) (compPubOfIdx 3)
      kyberCt0Bytes msg =
      preKeyWire none 7 9 1111 (ecKey (compPubOfIdx 0)) (compPubOfIdx 3)
      kyberCt0Bytes w) :
    msg = w :=
  preKeyWire_msg_inj hw heq

end Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Gamma7003
