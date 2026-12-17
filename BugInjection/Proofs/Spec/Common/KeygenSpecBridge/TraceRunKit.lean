/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState

/-!
# Shared `Traceful`, Step-Reduction, and Setup-Trace Helpers for `KeygenSpecBridge`

Consolidates `stepIn`, `Traceful` monad decomposition, trace `at?`/append, setup-trace
`BaseAttackerKnows`, `exposeKey`/`exposeSpqr`/`exposeSkipped`, and `aliceStart` run-shape helpers
shared across `StepSim`, `StepSimRuns`, `ForwardProj`, `SendRecvNoCol`, and `SendLift`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TraceRunKit

open scoped DY.Libsignal.Composed
open DY (ExecTrace ExecTraceTypes Participant ReachabilityConfig Trace Traceful)
open DY.Libsignal.PQXDH
  (BobKeyHandles BundleHandles HandshakeKeys KeyKind PQXDHEvent PQXDHState PreKeyMsgHandles
   aliceAgreement aliceHandshake bobAgreement bobHandshake encodeEC encodeKEM getKey lookupIdentity
   serializedIk)
open DY.Libsignal.TripleRatchet
  (KeyComponent PendingDecrypt SessionInfo TREvent TRSignalMsg TRState computeMac decryptInMemory
   exposeKey exposeSkipped exposeSpqr findRecvChain initAliceState initBobState kdfCk
   logMessageKeyAndStore messageDecrypt messageDecryptSkipped messageEncrypt messageVersion
   parseTrSignalMsg receiveSignalMsg trHonestWireMsg trMsgKeys verifyMacAndDecrypt)
open DY.Libsignal.Composed (ComposedEvent aliceStart bobStart)
open DY.Libsignal.Composed.Refinement
  (Step StepsWF VisEntry exposures newIndices newRandoms pqExposureAt randTerm runSteps stepIn
   trExposureAt)
open Symbolic.Swarm.COMPOSED.CompPresPQXDH
  (at?_append_cases at?_append_eq at?_append_of_lt baseAttackerKnows_append_ev
   baseAttackerKnows_append_net baseAttackerKnows_append_rnd baseAttackerKnows_append_st)
open Symbolic.Swarm.CREF.TR (EvE NetE RndE StE setupTr4 setupTr5)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (appendGenPq appendGenSpk setupTraceNExplicit)

/-! ## 1. Entry Abbreviations, `randTerm`, and `stepIn` Helpers -/

abbrev TREvE (ev : TREvent) : DY.ProtocolEvent.ExecEntryT TREvent := ⟨ev⟩
abbrev CEvE (ev : ComposedEvent) : DY.ProtocolEvent.ExecEntryT ComposedEvent := ⟨ev⟩
abbrev TRStE (me : Participant) (st : TRState) :
    DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState) :=
  ⟨⟨me, st⟩⟩

theorem randTerm_ne_of_ts_ne {i j n m : Nat} (h : i ≠ j) : randTerm i n ≠ randTerm j m :=
  fun he => h (congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he))

section StepInHelpers
variable (c : ReachabilityConfig)
  [inst : ReachabilityConfig.HasStep c DY.Libsignal.Composed.reachability]

theorem stepIn_preCond_eq (x : c.Input) (tr : ExecTrace) :
    DY.Libsignal.Composed.reachability.PreCond (stepIn c x) tr = c.PreCond x tr :=
  (inst.pf_pre x tr).symm

theorem stepIn_next_eq (x : c.Input) (tr : ExecTrace) :
    ((DY.Libsignal.Composed.reachability.step (stepIn c x)).2.run tr).2.val =
      ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (inst.pf_step x).symm

theorem stepIn_ok_eq (x : c.Input) (tr : ExecTrace) :
    ((DY.Libsignal.Composed.reachability.step (stepIn c x)).2.run tr).1.isSome =
      ((c.step x).2.run tr).1.isSome :=
  congrArg (fun s => (s.2.run tr).1.isSome) (inst.pf_step x).symm

theorem stepIn_ok_exists {x : c.Input} {tr : ExecTrace}
    (hok : ((DY.Libsignal.Composed.reachability.step (stepIn c x)).2.run tr).1.isSome = true) :
    ∃ ret, ((c.step x).2.run tr).1 = some ret :=
  Option.isSome_iff_exists.mp (by rwa [stepIn_ok_eq c x tr] at hok)

theorem stepIn_ok_of_some {x : c.Input} {tr : ExecTrace} {ret : (c.step x).1}
    (h : ((c.step x).2.run tr).1 = some ret) :
    ((DY.Libsignal.Composed.reachability.step (stepIn c x)).2.run tr).1.isSome = true :=
  (stepIn_ok_eq c x tr).trans (by rw [h]; rfl)

theorem stepIn_preCond_of {x : c.Input} {tr : ExecTrace} (h : c.PreCond x tr) :
    DY.Libsignal.Composed.reachability.PreCond (stepIn c x) tr :=
  (stepIn_preCond_eq c x tr).mpr h

end StepInHelpers

/-! ## 2. `Traceful` Monad Decomposition and Action Helpers -/

theorem run_bind_some {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr : ExecTrace} {b : β} (h : ((x >>= f).run tr).1 = some b) :
    ∃ a : α, (x.run tr).1 = some a ∧
      ((f a).run (x.run tr).2.val).1 = some b ∧
      ((x >>= f).run tr).2.val = ((f a).run (x.run tr).2.val).2.val := by
  rw [DY.Traceful.run_bind] at h ⊢
  cases hx : x.run tr with
  | mk o tr1 =>
    cases o with
    | none => rw [hx] at h; cases h
    | some a => rw [hx] at h; exact ⟨a, rfl, h, rfl⟩

theorem run_bind_eq {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr tr1 tr2 : ExecTrace} {a : α} {b : β}
    (hx1 : (x.run tr).1 = some a) (hx2 : (x.run tr).2.val = tr1)
    (hf1 : ((f a).run tr1).1 = some b) (hf2 : ((f a).run tr1).2.val = tr2) :
    ((x >>= f).run tr).1 = some b ∧ ((x >>= f).run tr).2.val = tr2 := by
  rw [DY.Traceful.run_bind]
  cases hx : x.run tr with
  | mk o tr' => rw [hx] at hx1 hx2; dsimp only at hx1 hx2; subst hx1 hx2; exact ⟨hf1, hf2⟩

theorem run_bind_pair {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr tr1 tr2 : ExecTrace} {a : α} {b : β}
    (hx : (x.run tr).1 = some a ∧ (x.run tr).2.val = tr1)
    (hf : ((f a).run tr1).1 = some b ∧ ((f a).run tr1).2.val = tr2) :
    ((x >>= f).run tr).1 = some b ∧ ((x >>= f).run tr).2.val = tr2 :=
  run_bind_eq hx.1 hx.2 hf.1 hf.2

theorem run_bind_tr_eq {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr tr1 : ExecTrace} {a : α} (h1 : (x.run tr).1 = some a) (h2 : (x.run tr).2.val = tr1) :
    ((x >>= f).run tr).2.val = ((f a).run tr1).2.val := by
  rw [DY.Traceful.run_bind]
  cases hx : x.run tr with
  | mk o tr' => rw [hx] at h1 h2; dsimp only at h1 h2; subst h1 h2; rfl

theorem run_bind_step {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr tr1 : ExecTrace} {a : α} (hx1 : (x.run tr).1 = some a) (hx2 : (x.run tr).2.val = tr1) :
    ((x >>= f).run tr).1 = ((f a).run tr1).1 ∧ ((x >>= f).run tr).2.val = ((f a).run tr1).2.val := by
  rw [DY.Traceful.run_bind]
  cases hx : x.run tr with
  | mk o tr' => rw [hx] at hx1 hx2; dsimp only at hx1 hx2; subst hx1 hx2; exact ⟨rfl, rfl⟩

theorem run_pure_bind {α β : Type} (a : α) (f : α → Traceful β) (tr : ExecTrace) :
    (Bind.bind (pure a) f).run tr = (f a).run tr := by
  rw [DY.Traceful.run_bind, DY.Traceful.run_pure]

theorem run_pure_eq {α : Type} (a : α) (tr : ExecTrace) :
    ((pure a : Traceful α).run tr).1 = some a ∧ ((pure a : Traceful α).run tr).2.val = tr := by
  simp [DY.Traceful.run_pure]

theorem run_le {α : Type} (x : Traceful α) (tr : ExecTrace) : tr ≤ (x.run tr).2.val :=
  (x.run tr).2.property

theorem run_guard_some {p : Prop} [Decidable p] {tr : ExecTrace} {u : Unit}
    (h : ((_root_.guard p : Traceful Unit).run tr).1 = some u) :
    p ∧ ((_root_.guard p : Traceful Unit).run tr).2.val = tr := by
  unfold _root_.guard at h ⊢
  by_cases hp : p <;> simp [hp, DY.Traceful.run_pure, DY.Traceful.run_failure] at h ⊢

theorem run_guard_of {p : Prop} [Decidable p] (hp : p) (tr : ExecTrace) :
    ((_root_.guard p : Traceful Unit).run tr).1 = some () ∧
    ((_root_.guard p : Traceful Unit).run tr).2.val = tr := by
  unfold _root_.guard; simp [hp, DY.Traceful.run_pure]

theorem run_guard_pure_of {α : Type} {p : Prop} [Decidable p] (hp : p) (a : α) (tr : ExecTrace) :
    ((do _root_.guard p; pure a : Traceful α).run tr).1 = some a ∧
    ((do _root_.guard p; pure a : Traceful α).run tr).2.val = tr :=
  run_bind_pair (run_guard_of hp tr) (run_pure_eq a tr)

theorem guardTrace_run_eq (p : ExecTrace → Bool) (tr : ExecTrace) :
    ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).1 = (if p tr then some () else none) ∧
    ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).2.val = tr := by
  unfold DY.Libsignal.TripleRatchet.guardTrace; rw [DY.Traceful.run_mk]
  by_cases hp : p tr = true <;> simp [hp]

theorem run_guardTrace_some {p : ExecTrace → Bool} {tr : ExecTrace} {u : Unit}
    (h : ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).1 = some u) :
    p tr = true ∧ ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).2.val = tr := by
  have hg := guardTrace_run_eq p tr; rw [hg.1] at h
  cases hp : p tr
  · simp [hp] at h
  · exact ⟨rfl, hg.2⟩

theorem run_guardTrace_of {p : ExecTrace → Bool} {tr : ExecTrace} (hp : p tr = true) :
    ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).1 = some () ∧
    ((DY.Libsignal.TripleRatchet.guardTrace p).run tr).2.val = tr := by
  have hg := guardTrace_run_eq p tr; simp only [hp, ↓reduceIte] at hg; exact hg

theorem run_pqGuardTrace_some {p : ExecTrace → Bool} {tr : ExecTrace} {u : Unit}
    (h : ((DY.Libsignal.PQXDH.guardTrace p).run tr).1 = some u) :
    p tr = true ∧ ((DY.Libsignal.PQXDH.guardTrace p).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.guardTrace at h ⊢; rw [DY.Traceful.run_mk] at h ⊢
  cases hp : p tr with | false => simp [hp] at h | true => exact ⟨rfl, rfl⟩

theorem run_pqGuardTrace_tr_eq (p : ExecTrace → Bool) (tr : ExecTrace) :
    ((DY.Libsignal.PQXDH.guardTrace p).run tr).2.val = tr := by
  unfold DY.Libsignal.PQXDH.guardTrace; rw [DY.Traceful.run_mk]

theorem run_genRand_eq (n : Nat) (tr : ExecTrace) :
    ((DY.Random.genRand n).run tr).1 = some (randTerm tr.length n) ∧
    ((DY.Random.genRand n).run tr).2.val = tr.append (RndE n) := by
  simp [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind, DY.Traceful.run_mk,
    DY.Traceful.run_pure, randTerm, RndE]

theorem run_sendMessage_eq (m : DY.Bytes) (tr : ExecTrace) :
    ((DY.Network.sendMessage m).run tr).1 = some tr.length ∧
    ((DY.Network.sendMessage m).run tr).2.val = tr.append (NetE m) := by
  simp [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk, NetE]

theorem run_receiveMessage_some {i : Nat} {tr : ExecTrace} {m : DY.Bytes}
    (h : ((DY.Network.receiveMessage i).run tr).1 = some m) :
    tr.getMessageSentAt i = some m ∧ ((DY.Network.receiveMessage i).run tr).2.val = tr := by
  rw [DY.Network.receiveMessage_eq_1, DY.Traceful.run_bind] at h ⊢
  rw [DY.Trace.getMessageSentAt_eq_1]
  simp only [DY.getEntry_eq_1, DY.Traceful.run_mk] at h ⊢
  cases hat : (tr.at? i : Option DY.Network.ExecEntryT) with
  | none => rw [hat] at h; cases h
  | some e =>
    rw [hat] at h; simp only [DY.Traceful.run_pure, Option.some.injEq] at h ⊢
    exact ⟨h, by simp [DY.getEntry_eq_1, DY.Traceful.run_mk, hat]⟩

theorem run_receiveMessage_of {i : Nat} {tr : ExecTrace} {m : DY.Bytes}
    (h : tr.getMessageSentAt i = some m) :
    ((DY.Network.receiveMessage i).run tr).1 = some m ∧
    ((DY.Network.receiveMessage i).run tr).2.val = tr := by
  rw [DY.Network.receiveMessage_eq_1, DY.Traceful.run_bind]
  rw [DY.Trace.getMessageSentAt_eq_1] at h
  simp only [DY.getEntry_eq_1, DY.Traceful.run_mk]
  cases hat : (tr.at? i : Option DY.Network.ExecEntryT) with
  | none => rw [hat] at h; cases h
  | some e =>
    rw [hat] at h; injection h with he; subst he
    simp [DY.getEntry_eq_1, DY.Traceful.run_mk, DY.Traceful.run_pure]

theorem run_logEvent_eq {Ev : Type}
    [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)] (ev : Ev) (tr : ExecTrace) :
    ((DY.ProtocolEvent.logEvent ev).run tr).1 = some () ∧
    ((DY.ProtocolEvent.logEvent ev).run tr).2.val =
      tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT Ev) := by
  simp [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
    DY.Traceful.run_mk, DY.Traceful.run_pure]

theorem run_storeLocalState_eq {S : Type}
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)] (me : Participant)
    (st : S) (tr : ExecTrace) :
    ((DY.PersistentLocalState.storeLocalState me st).run tr).1 = some tr.length ∧
    ((DY.PersistentLocalState.storeLocalState me st).run tr).2.val =
      tr.append (⟨⟨me, st⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState S)) := by
  simp [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]

theorem logEvent_sendMessage_run {E : Type} [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT E)]
    (ev : E) (m : DY.Bytes) (tr : ExecTrace) :
    ((do DY.ProtocolEvent.logEvent ev; DY.Network.sendMessage m).run tr).1 =
      some (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT E)).length ∧
    ((do DY.ProtocolEvent.logEvent ev; DY.Network.sendMessage m).run tr).2.val =
      (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT E)).append (NetE m) :=
  run_bind_pair (run_logEvent_eq ev tr) (run_sendMessage_eq m _)

private theorem getLocalState_run_eq (S : Type)
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    (p : Participant) (idx : Nat) (tr : ExecTrace) :
    ((DY.PersistentLocalState.getLocalState p idx : Traceful S).run tr).2.val = tr ∧
    (∀ st, ((DY.PersistentLocalState.getLocalState p idx : Traceful S).run tr).1 = some st ↔
      tr.getLocalStateAt S idx = some ⟨p, st⟩) := by
  rw [DY.PersistentLocalState.getLocalState_eq_1, DY.PersistentGlobalState.getGlobalState_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_bind, DY.getEntry_eq_1, DY.Traceful.run_mk]
  unfold DY.ExecTrace.getLocalStateAt
  cases (tr.at? idx : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState S))) with
  | none => exact ⟨rfl, fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩⟩
  | some e =>
    simp only [DY.Traceful.run_pure, Option.map_some, Option.some.injEq]
    by_cases hp : e.st.participant = p
    · simp only [hp, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_pure, Option.some.injEq]
      refine ⟨by simp, fun st => ⟨fun h => ?_, fun h => by rw [h]⟩⟩
      cases hls : e.st; rw [hls] at hp h; dsimp only at hp h; subst hp h; rfl
    · simp only [hp, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_failure]
      exact ⟨by simp, fun st => ⟨(fun h => by cases h), fun h => absurd (congrArg (·.participant) h) hp⟩⟩

theorem getLocalState_tr_eq (S : Type)
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    (p : Participant) (idx : Nat) (tr : ExecTrace) :
    ((DY.PersistentLocalState.getLocalState p idx : Traceful S).run tr).2.val = tr :=
  (getLocalState_run_eq S p idx tr).1

theorem run_getLocalState_some {S : Type}
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    {me : Participant} {i : Nat} {tr : ExecTrace} {st : S}
    (h : ((DY.PersistentLocalState.getLocalState me i : Traceful S).run tr).1 = some st) :
    tr.getLocalStateAt S i = some ⟨me, st⟩ ∧
    ((DY.PersistentLocalState.getLocalState me i : Traceful S).run tr).2.val = tr :=
  let hg := getLocalState_run_eq S me i tr; ⟨(hg.2 st).mp h, hg.1⟩

theorem run_getLocalState_of {S : Type}
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    {me : Participant} {i : Nat} {tr : ExecTrace} {st : S}
    (h : tr.getLocalStateAt S i = some ⟨me, st⟩) :
    ((DY.PersistentLocalState.getLocalState me i : Traceful S).run tr).1 = some st ∧
    ((DY.PersistentLocalState.getLocalState me i : Traceful S).run tr).2.val = tr :=
  let hg := getLocalState_run_eq S me i tr; ⟨(hg.2 st).mpr h, hg.1⟩

theorem getKey_run_cases (p : Participant) (idx : Nat) (k : KeyKind) (tr : ExecTrace) :
    ((getKey p idx k).run tr).2.val = tr ∧
    (∀ sk, ((getKey p idx k).run tr).1 = some sk →
      tr.getLocalStateAt PQXDHState idx = some ⟨p, { kind := k, sk := sk }⟩) := by
  unfold getKey; rw [DY.Traceful.run_bind]
  have htr := getLocalState_tr_eq PQXDHState p idx tr
  cases h1 : (DY.PersistentLocalState.getLocalState p idx : Traceful PQXDHState).run tr with
  | mk o tr1 =>
    rw [h1] at htr; dsimp only at htr
    cases o with
    | none => exact ⟨htr, fun _ h => by cases h⟩
    | some st =>
      dsimp only; rw [htr]
      by_cases hk : st.kind = k
      · simp only [hk, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_pure, Option.some.injEq]
        refine ⟨trivial, fun sk hsk => ?_⟩
        subst hsk; have hst := (run_getLocalState_some (by rw [h1])).1
        cases st; dsimp only at hk ⊢; subst hk; exact hst
      · simp only [hk, _root_.guard, ↓reduceIte, DY.Traceful.run_bind, DY.Traceful.run_failure]
        exact ⟨trivial, fun _ h => by cases h⟩

theorem run_getKey_some {p : Participant} {i : Nat} {k : KeyKind} {tr : ExecTrace}
    {sk : DY.Bytes} (h : ((getKey p i k).run tr).1 = some sk) :
    tr.getLocalStateAt PQXDHState i = some ⟨p, { kind := k, sk := sk }⟩ ∧
    ((getKey p i k).run tr).2.val = tr :=
  let hc := getKey_run_cases p i k tr; ⟨hc.2 sk h, hc.1⟩

theorem run_getKey_of {p : Participant} {i : Nat} {k : KeyKind} {tr : ExecTrace}
    {sk : DY.Bytes} (h : tr.getLocalStateAt PQXDHState i = some ⟨p, { kind := k, sk := sk }⟩) :
    ((getKey p i k).run tr).1 = some sk ∧ ((getKey p i k).run tr).2.val = tr :=
  run_bind_pair (run_getLocalState_of h) (run_guard_pure_of (rfl : k = k) sk tr)

theorem run_lookupIdentity_some {p : Participant} {i : Nat} {tr : ExecTrace}
    {res : DY.Bytes × DY.Bytes} (h : ((lookupIdentity p i).run tr).1 = some res) :
    (∃ hon, tr.getEventAt PQXDHEvent i = some (.IdentityRegistered p res.1 res.2 hon)) ∧
    ((lookupIdentity p i).run tr).2.val = tr := by
  unfold lookupIdentity at h ⊢
  rw [DY.Traceful.run_bind, DY.getEntry_eq_1, DY.Traceful.run_mk] at h ⊢
  rw [DY.Trace.getEventAt_eq_1]
  cases hat : (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
  | none => rw [hat] at h; cases h
  | some e0 =>
    rw [hat] at h; dsimp only at h ⊢
    cases hev : e0.ev with
    | IdentityRegistered p' ik vk hon =>
      rw [hev] at h
      obtain ⟨_, h3, h4, htr2⟩ := run_bind_some h
      obtain ⟨hp, hgtr⟩ := run_guard_some h3
      rw [hgtr] at h4 htr2; simp only [DY.Traceful.run_pure, Option.some.injEq] at h4 htr2
      subst hp h4; exact ⟨⟨hon, rfl⟩, htr2⟩
    | _ => rw [hev, DY.Traceful.run_failure] at h; cases h

theorem run_lookupIdentity_of {p : Participant} {i : Nat} {tr : ExecTrace}
    {ik vk : DY.Bytes} {hon : Bool}
    (h : tr.getEventAt PQXDHEvent i = some (.IdentityRegistered p ik vk hon)) :
    ((lookupIdentity p i).run tr).1 = some (ik, vk) ∧
    ((lookupIdentity p i).run tr).2.val = tr := by
  unfold lookupIdentity; rw [DY.Trace.getEventAt_eq_1] at h
  cases hat : (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with
  | none => rw [hat] at h; cases h
  | some e0 =>
    rw [hat, Option.some.injEq] at h
    refine run_bind_pair (by simp [DY.getEntry_eq_1, DY.Traceful.run_mk, hat] :
        ((DY.getEntry i : Traceful (DY.ProtocolEvent.ExecEntryT PQXDHEvent)).run tr).1 = some e0 ∧
        ((DY.getEntry i : Traceful (DY.ProtocolEvent.ExecEntryT PQXDHEvent)).run tr).2.val = tr) ?_
    rw [h]; exact run_guard_pure_of (rfl : p = p) (ik, vk) tr

theorem run_receiveSignalMsg_some {msgIdx : Nat} {tr : ExecTrace} {msg : TRSignalMsg}
    (h : ((receiveSignalMsg msgIdx).run tr).1 = some msg) :
    (∃ raw, tr.getMessageSentAt msgIdx = some raw ∧
      parseTrSignalMsg raw = some msg ∧ msg.version = messageVersion) ∧
    ((receiveSignalMsg msgIdx).run tr).2.val = tr := by
  unfold receiveSignalMsg at h ⊢
  obtain ⟨raw, h1, h2, htr1⟩ := run_bind_some h
  obtain ⟨hraw, htr_r⟩ := run_receiveMessage_some h1; rw [htr_r] at h2 htr1
  cases hp : parseTrSignalMsg raw with
  | none => rw [hp, DY.Traceful.run_failure] at h2; cases h2
  | some m =>
    rw [hp] at h2 htr1
    obtain ⟨_, h3, h4, htr2⟩ := run_bind_some h2
    obtain ⟨hver, htr_g⟩ := run_guard_some h3; rw [htr_g] at h4 htr2
    simp only [DY.Traceful.run_pure, Option.some.injEq] at h4 htr2; subst h4
    exact ⟨⟨raw, hraw, hp, hver⟩, htr1.trans htr2⟩

theorem run_receiveSignalMsg_of {msgIdx : Nat} {tr : ExecTrace} {raw : DY.Bytes}
    {msg : TRSignalMsg} (hraw : tr.getMessageSentAt msgIdx = some raw)
    (hp : parseTrSignalMsg raw = some msg) (hver : msg.version = messageVersion) :
    ((receiveSignalMsg msgIdx).run tr).1 = some msg ∧
    ((receiveSignalMsg msgIdx).run tr).2.val = tr := by
  unfold receiveSignalMsg
  refine run_bind_pair (run_receiveMessage_of hraw) ?_
  rw [hp]; exact run_guard_pure_of hver msg tr

theorem run_traceLength_eq (tr : ExecTrace) :
    ((DY.Libsignal.TripleRatchet.traceLength).run tr).1 = some tr.length ∧
    ((DY.Libsignal.TripleRatchet.traceLength).run tr).2.val = tr := by
  simp [DY.Libsignal.TripleRatchet.traceLength, DY.Traceful.run_mk]

theorem run_getEntry_trEv_some {i : Nat} {tr : ExecTrace}
    {e : DY.ProtocolEvent.ExecEntryT TREvent}
    (h : ((DY.getEntry i : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr).1 = some e) :
    tr.getEventAt TREvent i = some e.ev ∧
    ((DY.getEntry i : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr).2.val = tr := by
  simp only [DY.getEntry_eq_1, DY.Traceful.run_mk] at h ⊢
  refine ⟨?_, trivial⟩; rw [DY.Trace.getEventAt_eq_1]
  cases hat : (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
  | none => rw [hat] at h; cases h
  | some e0 => rw [hat] at h; injection h with h; subst h; rfl

theorem run_verifyMacAndDecrypt_props {st : TRState} {msg : TRSignalMsg}
    {pqSalt seed pt : DY.Bytes} {tr : ExecTrace}
    (h : ((verifyMacAndDecrypt st msg pqSalt seed).run tr).1 = some pt) :
    ((verifyMacAndDecrypt st msg pqSalt seed).run tr).2.val = tr ∧
    msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire ∧
    (DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext : Option DY.Bytes) = some pt := by
  unfold verifyMacAndDecrypt at h ⊢
  obtain ⟨_, h1, h2, htr⟩ := run_bind_some h
  obtain ⟨hmac, htr_g⟩ := run_guard_some h1; rw [htr_g] at h2 htr
  dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift] at h2 htr
  rw [DY.Traceful.run_mk] at h2 htr; exact ⟨htr, hmac, h2⟩

theorem run_verifyMacAndDecrypt_tr {st : TRState} {msg : TRSignalMsg}
    {pqSalt seed pt : DY.Bytes} {tr : ExecTrace}
    (h : ((verifyMacAndDecrypt st msg pqSalt seed).run tr).1 = some pt) :
    ((verifyMacAndDecrypt st msg pqSalt seed).run tr).2.val = tr :=
  (run_verifyMacAndDecrypt_props h).1

/-! ## 3. Trace `at?`, Append, and Setup-Trace Helpers -/

theorem append_length {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).length = tr.length + 1 := by
  simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

theorem at?_of_ge {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {i : Nat}
    (h : tr.length ≤ i) : (tr.at? i : Option E) = none := by
  unfold DY.Trace.at?; split_ifs with hlt <;> [omega; rfl]

theorem at?_le_some {E : Type} [ExecTraceTypes.Has E] {tr₁ tr₂ : ExecTrace}
    (hle : tr₁ ≤ tr₂) {i : Nat} {e : E} (h : (tr₁.at? i : Option E) = some e) :
    (tr₂.at? i : Option E) = some e := by
  have hi : i < tr₁.length := by
    by_contra hge; rw [at?_of_ge (Nat.le_of_not_lt hge)] at h; cases h
  have hi' : i < tr₂.length := Nat.lt_of_lt_of_le hi (DY.Trace.length_le _ _ hle)
  rw [← h]; simp only [DY.Trace.at?, hi, hi', ↓reduceDIte]
  rw [← DY.Trace.at_le tr₁ tr₂ i hi hle]

theorem getMessageSentAt_eq_map (tr : ExecTrace) (i : Nat) :
    tr.getMessageSentAt i = (tr.at? i : Option DY.Network.ExecEntryT).map (·.msg) := by
  rw [DY.Trace.getMessageSentAt_eq_1]; cases (tr.at? i : Option DY.Network.ExecEntryT) <;> rfl

theorem getEventAt_eq_map (Ev : Type) [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    (tr : ExecTrace) (i : Nat) :
    tr.getEventAt Ev i = (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT Ev)).map (·.ev) := by
  rw [DY.Trace.getEventAt_eq_1]; cases (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT Ev)) <;> rfl

theorem at?_map_le {E α : Type} [ExecTraceTypes.Has E] {tr₁ tr₂ : ExecTrace}
    {f : E → α} {i : Nat} {a : α} (hle : tr₁ ≤ tr₂) (h : (tr₁.at? i : Option E).map f = some a) :
    (tr₂.at? i : Option E).map f = some a := by
  rcases Option.map_eq_some_iff.mp h with ⟨e, he, rfl⟩; rw [at?_le_some hle he]; rfl

theorem at?_map_lt {E α : Type} [ExecTraceTypes.Has E] {tr : ExecTrace}
    {f : E → α} {i : Nat} {a : α} (h : (tr.at? i : Option E).map f = some a) : i < tr.length := by
  rcases Option.map_eq_some_iff.mp h with ⟨e, he, _⟩
  by_contra hge; rw [at?_of_ge (Nat.le_of_not_lt hge)] at he; cases he

theorem getLocalStateAt_le {S : Type}
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    {tr₁ tr₂ : ExecTrace} {i : Nat} {ls : DY.PersistentLocalState.LocalState S}
    (hle : tr₁ ≤ tr₂) (h : tr₁.getLocalStateAt S i = some ls) : tr₂.getLocalStateAt S i = some ls :=
  at?_map_le hle h

theorem getLocalStateAt_lt_len {S : Type}
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    {tr : ExecTrace} {i : Nat} {ls : DY.PersistentLocalState.LocalState S}
    (h : tr.getLocalStateAt S i = some ls) : i < tr.length :=
  at?_map_lt h

theorem at?_append_other_same {E E2 : Type} [ExecTraceTypes.Has E] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E)
    (hproj : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option E2) = none)
    (i : Nat) : ((tr.append e).at? i : Option E2) = (tr.at? i : Option E2) := by
  by_cases hlt : i < tr.length
  · exact at?_append_of_lt tr e hlt
  · rw [at?_of_ge (Nat.le_of_not_lt hlt)]
    cases h : ((tr.append e).at? i : Option E2) with
    | none => rfl
    | some e2 =>
      rcases at?_append_cases h with ⟨hlt', _⟩ | ⟨_, hp⟩
      · exact absurd hlt' hlt
      · rw [hproj] at hp; cases hp

theorem getMessageSentAt_append_self (tr : ExecTrace) (m : DY.Bytes) :
    (tr.append (NetE m)).getMessageSentAt tr.length = some m := by
  rw [getMessageSentAt_eq_map, at?_append_eq]; rfl

theorem getMessageSentAt_append_of_lt {E : Type} [ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E) {i : Nat} (hi : i < tr.length) :
    (tr.append e).getMessageSentAt i = tr.getMessageSentAt i := by
  rw [getMessageSentAt_eq_map, getMessageSentAt_eq_map, at?_append_of_lt tr e hi]

theorem getMessageSentAt_append_other {E : Type} [ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E)
    (hp : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option DY.Network.ExecEntryT) = none)
    (i : Nat) : (tr.append e).getMessageSentAt i = tr.getMessageSentAt i := by
  rw [getMessageSentAt_eq_map, getMessageSentAt_eq_map, at?_append_other_same tr e hp i]

theorem getEventAt_append_self {Ev : Type}
    [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)] (tr : ExecTrace) (ev : Ev) :
    (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT Ev)).getEventAt Ev tr.length = some ev := by
  rw [getEventAt_eq_map, at?_append_eq]; rfl

theorem getEventAt_append_of_lt {E Ev : Type} [ExecTraceTypes.Has E]
    [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    (tr : ExecTrace) (e : E) {i : Nat} (hi : i < tr.length) :
    (tr.append e).getEventAt Ev i = tr.getEventAt Ev i := by
  rw [getEventAt_eq_map, getEventAt_eq_map, at?_append_of_lt tr e hi]

theorem getEventAt_append_other {E Ev : Type} [ExecTraceTypes.Has E]
    [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)] (tr : ExecTrace) (e : E)
    (hp : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT Ev)) = none)
    (i : Nat) : (tr.append e).getEventAt Ev i = tr.getEventAt Ev i := by
  rw [getEventAt_eq_map, getEventAt_eq_map, at?_append_other_same tr e hp i]

theorem getLocalStateAt_append_self {S : Type}
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    (tr : ExecTrace) (me : Participant) (st : S) :
    DY.ExecTrace.getLocalStateAt S
      (tr.append (⟨⟨me, st⟩⟩ : DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState S))) tr.length = some ⟨me, st⟩ := by
  unfold DY.ExecTrace.getLocalStateAt; rw [at?_append_eq]; rfl

theorem getLocalStateAt_append_of_lt {E S : Type} [ExecTraceTypes.Has E]
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)]
    (tr : ExecTrace) (e : E) {i : Nat} (hi : i < tr.length) :
    DY.ExecTrace.getLocalStateAt S (tr.append e) i = tr.getLocalStateAt S i := by
  unfold DY.ExecTrace.getLocalStateAt; rw [at?_append_of_lt tr e hi]

theorem getLocalStateAt_append_other {E S : Type} [ExecTraceTypes.Has E]
    [ExecTraceTypes.Has (DY.PersistentLocalState.State.ExecEntryT S)] (tr : ExecTrace) (e : E)
    (hp : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState S))) = none)
    (i : Nat) : DY.ExecTrace.getLocalStateAt S (tr.append e) i = tr.getLocalStateAt S i := by
  unfold DY.ExecTrace.getLocalStateAt; rw [at?_append_other_same tr e hp i]

theorem appendGenSpk_len (tr : ExecTrace) (p : Participant) (ik : DY.Bytes) :
    (appendGenSpk tr p ik).length = tr.length + 6 := by
  unfold appendGenSpk; simp only [append_length]

theorem appendGenPq_len (tr : ExecTrace) (p : Participant) (ik : DY.Bytes) :
    (appendGenPq tr p ik).length = tr.length + 6 := by
  unfold appendGenPq; simp only [append_length]

theorem append6_le {E₁ E₂ E₃ E₄ E₅ E₆ : Type}
    [ExecTraceTypes.Has E₁] [ExecTraceTypes.Has E₂] [ExecTraceTypes.Has E₃]
    [ExecTraceTypes.Has E₄] [ExecTraceTypes.Has E₅] [ExecTraceTypes.Has E₆]
    (tr : ExecTrace) (e₁ : E₁) (e₂ : E₂) (e₃ : E₃) (e₄ : E₄) (e₅ : E₅) (e₆ : E₆) :
    tr ≤ (((((tr.append e₁).append e₂).append e₃).append e₄).append e₅).append e₆ :=
  DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _
    (DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _
      (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _))
    (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _)) (DY.Trace.append_le _ _)

theorem appendGenSpk_le (tr : ExecTrace) (p : Participant) (ik : DY.Bytes) :
    tr ≤ appendGenSpk tr p ik := append6_le _ _ _ _ _ _ _

theorem appendGenPq_le (tr : ExecTrace) (p : Participant) (ik : DY.Bytes) :
    tr ≤ appendGenPq tr p ik := append6_le _ _ _ _ _ _ _

section SetupAtNone
variable {E : Type} [ExecTraceTypes.Has E]
  (hnet : ∀ m : DY.Bytes,
    (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (NetE m) : ExecTrace.Entry) : Option E) = none)
  (hrnd : ∀ n : Nat,
    (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (RndE n) : ExecTrace.Entry) : Option E) = none)
  (hev : ∀ e : PQXDHEvent,
    (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (EvE e) : ExecTrace.Entry) : Option E) = none)
  (hst : ∀ p s,
    (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (StE p s) : ExecTrace.Entry) : Option E) = none)
include hnet hrnd hev hst

theorem at?_setupTr4_none (a b : Participant) (i : Nat) : ((setupTr4 a b).at? i : Option E) = none := by
  unfold setupTr4 Symbolic.Swarm.CREF.TR.setupTr3 Symbolic.Swarm.CREF.TR.setupTr2
    Symbolic.Swarm.CREF.TR.setupTr1
  repeat' (first
    | rw [at?_append_other_same (E2 := E) _ (NetE _) (hnet _)]
    | rw [at?_append_other_same (E2 := E) _ (RndE _) (hrnd _)]
    | rw [at?_append_other_same (E2 := E) _ (EvE _) (hev _)]
    | rw [at?_append_other_same (E2 := E) _ (StE _ _) (hst _ _)])
  simp [DY.Trace.at?, DY.Trace.length_eq_1]

theorem at?_setupTr5_none (a b : Participant) (i : Nat) : ((setupTr5 a b).at? i : Option E) = none := by
  unfold setupTr5
  rw [at?_append_other_same _ (NetE _) (hnet _), at?_append_other_same _ (StE _ _) (hst _ _),
      at?_append_other_same _ (EvE _) (hev _), at?_append_other_same _ (RndE _) (hrnd _)]
  exact at?_setupTr4_none hnet hrnd hev hst a b i

theorem at?_appendGenSpk_other (tr : ExecTrace) (p : Participant) (ik : DY.Bytes) (i : Nat) :
    ((appendGenSpk tr p ik).at? i : Option E) = (tr.at? i : Option E) := by
  unfold appendGenSpk
  rw [at?_append_other_same _ (NetE _) (hnet _), at?_append_other_same _ (NetE _) (hnet _),
      at?_append_other_same _ (StE _ _) (hst _ _), at?_append_other_same _ (EvE _) (hev _),
      at?_append_other_same _ (RndE _) (hrnd _), at?_append_other_same _ (RndE _) (hrnd _)]

theorem at?_appendGenPq_other (tr : ExecTrace) (p : Participant) (ik : DY.Bytes) (i : Nat) :
    ((appendGenPq tr p ik).at? i : Option E) = (tr.at? i : Option E) := by
  unfold appendGenPq
  rw [at?_append_other_same _ (NetE _) (hnet _), at?_append_other_same _ (NetE _) (hnet _),
      at?_append_other_same _ (StE _ _) (hst _ _), at?_append_other_same _ (EvE _) (hev _),
      at?_append_other_same _ (RndE _) (hrnd _), at?_append_other_same _ (RndE _) (hrnd _)]

theorem at?_setupTraceNExplicit_none (a b : Participant) (w : Bool) (i : Nat) :
    ((setupTraceNExplicit a b w).at? i : Option E) = none := by
  unfold setupTraceNExplicit
  cases w <;> simp only [Bool.false_eq_true, ↓reduceIte,
    at?_appendGenPq_other hnet hrnd hev hst, at?_appendGenSpk_other hnet hrnd hev hst,
    at?_setupTr4_none hnet hrnd hev hst, at?_setupTr5_none hnet hrnd hev hst]

end SetupAtNone

theorem baseAttackerKnows_setupTr4 (a b : Participant) (x : DY.Bytes) :
    (setupTr4 a b).BaseAttackerKnows x ↔
      x = DY.DiffieHellman.dhPk (randTerm 0 32) ∨ x = DY.Signature.vk (randTerm 0 32) ∨
      x = DY.DiffieHellman.dhPk (randTerm 5 32) ∨ x = DY.Signature.vk (randTerm 5 32) ∨
      x = DY.DiffieHellman.dhPk (randTerm 10 32) ∨
      x = DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
            (encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))) ∨
      x = DY.PQKem.kemPk (randTerm 16 64) ∨
      x = DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
            (encodeKEM (DY.PQKem.kemPk (randTerm 16 64))) := by
  unfold setupTr4 Symbolic.Swarm.CREF.TR.setupTr3 Symbolic.Swarm.CREF.TR.setupTr2
    Symbolic.Swarm.CREF.TR.setupTr1
  simp only [baseAttackerKnows_append_net, baseAttackerKnows_append_rnd,
    baseAttackerKnows_append_ev, baseAttackerKnows_append_st, DY.Trace.BaseAttackerKnows_eq_1]
  tauto

theorem baseAttackerKnows_setupTr5 (a b : Participant) (x : DY.Bytes) :
    (setupTr5 a b).BaseAttackerKnows x ↔
      (setupTr4 a b).BaseAttackerKnows x ∨ x = DY.DiffieHellman.dhPk (randTerm 22 32) := by
  unfold setupTr5
  simp only [baseAttackerKnows_append_net, baseAttackerKnows_append_rnd,
    baseAttackerKnows_append_ev, baseAttackerKnows_append_st]; tauto

theorem baseAttackerKnows_appendGenSpk (tr : ExecTrace) (p : Participant) (ik x : DY.Bytes) :
    (appendGenSpk tr p ik).BaseAttackerKnows x ↔
      x = DY.DiffieHellman.dhPk (randTerm tr.length 32) ∨
      x = DY.Signature.sign ik (randTerm (tr.length + 1) 64)
        (encodeEC (DY.DiffieHellman.dhPk (randTerm tr.length 32))) ∨
      tr.BaseAttackerKnows x := by
  unfold appendGenSpk
  simp only [baseAttackerKnows_append_net, baseAttackerKnows_append_rnd,
    baseAttackerKnows_append_ev, baseAttackerKnows_append_st]; tauto

theorem baseAttackerKnows_appendGenPq (tr : ExecTrace) (p : Participant) (ik x : DY.Bytes) :
    (appendGenPq tr p ik).BaseAttackerKnows x ↔
      x = DY.PQKem.kemPk (randTerm tr.length 64) ∨
      x = DY.Signature.sign ik (randTerm (tr.length + 1) 64)
        (encodeKEM (DY.PQKem.kemPk (randTerm tr.length 64))) ∨
      tr.BaseAttackerKnows x := by
  unfold appendGenPq
  simp only [baseAttackerKnows_append_net, baseAttackerKnows_append_rnd,
    baseAttackerKnows_append_ev, baseAttackerKnows_append_st]; tauto

/-! ## 4. Shared Step-Shape, Exposure, and `aliceStart` Lemmas -/

theorem stepsWF_append {ss1 ss2 : List Step} {tr : ExecTrace} :
    StepsWF (ss1 ++ ss2) tr ↔ StepsWF ss1 tr ∧ StepsWF ss2 (runSteps ss1 tr) := by
  induction ss1 generalizing tr with
  | nil => simp [StepsWF, runSteps]
  | cons s ss ih => simp only [List.cons_append, StepsWF, runSteps, ih, and_assoc]

theorem exposures_self (tr : ExecTrace) : exposures tr tr = [] := by simp [exposures, newIndices]

theorem exposures_kind_leak {tr tr' : ExecTrace} {u : VisEntry}
    (hu : u ∈ exposures tr tr') : u.kind = .leak := by
  unfold exposures at hu
  rcases List.mem_append.mp hu with h1 | h2
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp h1; unfold pqExposureAt at hj
    cases hget : tr'.getEventAt PQXDHEvent j with
    | none => rw [hget] at hj; cases hj
    | some ev => rw [hget] at hj; cases ev <;> simp only [Option.some.injEq, reduceCtorEq] at hj; all_goals (subst hj; rfl)
  · obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp h2; unfold trExposureAt at hj
    cases hget : tr'.getEventAt TREvent j with
    | none => rw [hget] at hj; cases hj
    | some ev => rw [hget] at hj; cases ev <;> simp only [Option.some.injEq, reduceCtorEq] at hj; all_goals (subst hj; rfl)

/-- Predicate identifying the six `expose*` `TREvent` constructors. -/
@[expose] def IsExposeTREvent : TREvent → Prop
  | .ExposedRK _ _ _ | .ExposedDHs _ _ _ | .ExposedCKs _ _ _ _ | .ExposedCKr _ _ _ _
  | .ExposedSpqr _ _ _ | .ExposedMK _ _ _ _ => True
  | _ => False

/-- Unified characterization of `exposeKey`, `exposeSpqr`, and `exposeSkipped` (with `IsExposeTREvent`). -/
theorem expose_step_cases_ev {s : Step} {tr : ExecTrace}
    (hs : (∃ me idx k, s = .exposeKey me idx k) ∨ (∃ me idx, s = .exposeSpqr me idx) ∨
      (∃ idx, s = .exposeSkipped idx)) :
    (s.ok tr = false ∧ s.next tr = tr) ∨
    (s.ok tr = true ∧ ∃ (ev : TREvent) (val : DY.Bytes),
      s.next tr = (tr.append (TREvE ev)).append (NetE val) ∧
      IsExposeTREvent ev ∧
      ((∃ me idx st, tr.getLocalStateAt TRState idx = some ⟨me, st⟩ ∧
        (val = st.rk ∨ val = st.dhs ∨ val = st.cks ∨ val = st.spqr ∨
          ∃ c ∈ st.recv, val = c.chainKey)) ∨
       (∃ idx si pk n rIdx srcIdx,
        tr.getEventAt TREvent idx = some (.SkippedKeyStored si pk n val rIdx srcIdx)))) := by
  have hret : ∀ (ev : TREvent) (val : DY.Bytes), IsExposeTREvent ev →
      ((∃ me idx st, tr.getLocalStateAt TRState idx = some ⟨me, st⟩ ∧
        (val = st.rk ∨ val = st.dhs ∨ val = st.cks ∨ val = st.spqr ∨
          ∃ c ∈ st.recv, val = c.chainKey)) ∨
       (∃ idx si pk n rIdx srcIdx,
        tr.getEventAt TREvent idx = some (.SkippedKeyStored si pk n val rIdx srcIdx))) →
      (((do DY.ProtocolEvent.logEvent ev; DY.Network.sendMessage val).run tr).1.isSome = true ∧
        ∃ ev' val', ((do DY.ProtocolEvent.logEvent ev; DY.Network.sendMessage val).run tr).2.val =
          (tr.append (TREvE ev')).append (NetE val') ∧
        IsExposeTREvent ev' ∧
        ((∃ me idx st, tr.getLocalStateAt TRState idx = some ⟨me, st⟩ ∧
          (val' = st.rk ∨ val' = st.dhs ∨ val' = st.cks ∨ val' = st.spqr ∨
            ∃ c ∈ st.recv, val' = c.chainKey)) ∨
         (∃ idx si pk n rIdx srcIdx,
          tr.getEventAt TREvent idx = some (.SkippedKeyStored si pk n val' rIdx srcIdx)))) :=
    fun ev val hev hsrc =>
      let h := logEvent_sendMessage_run ev val tr
      ⟨by rw [h.1]; rfl, ev, val, h.2, hev, hsrc⟩
  rcases hs with ⟨me, idx, k, rfl⟩ | ⟨me, idx, rfl⟩ | ⟨idx, rfl⟩
  · unfold Step.ok Step.next Step.toInput
    rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, idx, k) tr,
      stepIn_next_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, idx, k) tr]
    dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability]; unfold exposeKey
    rw [DY.Traceful.run_bind]; have htr := getLocalState_tr_eq TRState me idx tr
    cases h1 : (DY.PersistentLocalState.getLocalState me idx : Traceful TRState).run tr with
    | mk o tr1 =>
      rw [h1] at htr; dsimp only at htr
      cases o with
      | none => exact Or.inl ⟨rfl, htr⟩
      | some st =>
        have hst := (run_getLocalState_some (by rw [h1])).1; dsimp only; rw [htr]
        cases k with
        | rk => exact Or.inr (hret _ _ trivial (Or.inl ⟨me, idx, st, hst, Or.inl rfl⟩))
        | dhs => exact Or.inr (hret _ _ trivial (Or.inl ⟨me, idx, st, hst, Or.inr (Or.inl rfl)⟩))
        | cks => exact Or.inr (hret _ _ trivial (Or.inl ⟨me, idx, st, hst, Or.inr (Or.inr (Or.inl rfl))⟩))
        | ckr pk =>
          dsimp only
          cases hf : findRecvChain st.recv pk with
          | none => exact Or.inl (by simp [DY.Traceful.run_failure])
          | some c =>
            exact Or.inr (hret _ _ trivial
              (Or.inl ⟨me, idx, st, hst, Or.inr (Or.inr (Or.inr (Or.inr ⟨c, List.mem_of_find?_eq_some hf, rfl⟩)))⟩))
  · unfold Step.ok Step.next Step.toInput
    rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, idx) tr,
      stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, idx) tr]
    dsimp only [DY.Libsignal.TripleRatchet.exposeSpqr.reachability]; unfold exposeSpqr
    rw [DY.Traceful.run_bind]; have htr := getLocalState_tr_eq TRState me idx tr
    cases h1 : (DY.PersistentLocalState.getLocalState me idx : Traceful TRState).run tr with
    | mk o tr1 =>
      rw [h1] at htr; dsimp only at htr
      cases o with
      | none => exact Or.inl ⟨rfl, htr⟩
      | some st =>
        have hst := (run_getLocalState_some (by rw [h1])).1; dsimp only; rw [htr]
        exact Or.inr (hret _ _ trivial
          (Or.inl ⟨me, idx, st, hst, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩))
  · unfold Step.ok Step.next Step.toInput
    rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability idx tr,
      stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability idx tr]
    dsimp only [DY.Libsignal.TripleRatchet.exposeSkipped.reachability]; unfold exposeSkipped
    rw [DY.Traceful.run_bind, DY.getEntry_eq_1, DY.Traceful.run_mk]
    cases hat : (tr.at? idx : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some e =>
      dsimp only
      cases hev : e.ev with
      | SkippedKeyStored si pk n seed rIdx srcIdx =>
        dsimp only; rw [DY.Traceful.run_bind]
        unfold DY.Libsignal.TripleRatchet.guardTrace; rw [DY.Traceful.run_mk]
        split_ifs
        · exact Or.inr (hret _ _ trivial
            (Or.inr ⟨idx, si, pk, n, rIdx, srcIdx, by rw [getEventAt_eq_map, hat]; simp [hev]⟩))
        · exact Or.inl ⟨rfl, rfl⟩
      | _ => exact Or.inl (by simp [DY.Traceful.run_failure])

/-- Unified characterization of `exposeKey`, `exposeSpqr`, and `exposeSkipped`. -/
theorem expose_step_cases {s : Step} {tr : ExecTrace}
    (hs : (∃ me idx k, s = .exposeKey me idx k) ∨ (∃ me idx, s = .exposeSpqr me idx) ∨
      (∃ idx, s = .exposeSkipped idx)) :
    (s.ok tr = false ∧ s.next tr = tr) ∨
    (s.ok tr = true ∧ ∃ (ev : TREvent) (val : DY.Bytes),
      s.next tr = (tr.append (TREvE ev)).append (NetE val) ∧
      (∀ si pk n seed rIdx srcIdx, ev ≠ .SkippedKeyStored si pk n seed rIdx srcIdx) ∧
      ((∃ me idx st, tr.getLocalStateAt TRState idx = some ⟨me, st⟩ ∧
        (val = st.rk ∨ val = st.dhs ∨ val = st.cks ∨ val = st.spqr ∨
          ∃ c ∈ st.recv, val = c.chainKey)) ∨
       (∃ idx si pk n rIdx srcIdx,
        tr.getEventAt TREvent idx = some (.SkippedKeyStored si pk n val rIdx srcIdx)))) :=
  (expose_step_cases_ev hs).elim Or.inl fun ⟨hok, ev, val, hnext, hev, hsrc⟩ =>
    Or.inr ⟨hok, ev, val, hnext, (fun _ _ _ _ _ _ h => by subst h; cases hev), hsrc⟩

local macro "trk_bind" pat:rcasesPat hres:ident h:ident htr:ident lem:term:max : tactic =>
  `(tactic| (obtain ⟨$pat, h1_, $h:ident, htr_⟩ := run_bind_some $h:ident
             have $hres:ident := $lem h1_
             rw [($hres:ident).2] at $h:ident htr_
             have $htr:ident := ($htr:ident).trans htr_))

local macro "trk_step_eq" h:ident htr:ident eqterm:term:max : tactic =>
  `(tactic| (obtain ⟨_, _, $h:ident, htr_⟩ := run_bind_some $h:ident
             rw [($eqterm).2] at $h:ident htr_
             have $htr:ident := ($htr:ident).trans htr_))

theorem compromise_step_cases {s : Step} {tr : ExecTrace}
    (hs : (∃ p idx, s = .compromiseIK p idx) ∨ (∃ b idx, s = .compromiseSPK b idx) ∨
      (∃ b idx, s = .compromiseOPK b idx))
    (hok : s.ok tr = true) :
    ∃ (p : Participant) (idx : Nat) (k : KeyKind) (sk : DY.Bytes) (ev : PQXDHEvent),
      k ≠ .pqPrekey ∧
      tr.getLocalStateAt PQXDHState idx = some ⟨p, { kind := k, sk }⟩ ∧
      (ev = .CompromisedIK p (DY.DiffieHellman.dhPk sk) ∨
       ev = .CompromisedSPK p (DY.DiffieHellman.dhPk sk) ∨
       ev = .CompromisedOPK p (DY.DiffieHellman.dhPk sk)) ∧
      s.next tr = (tr.append (EvE ev)).append (NetE sk) := by
  rcases hs with ⟨p, idx, rfl⟩ | ⟨b, idx, rfl⟩ | ⟨b, idx, rfl⟩
  · obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.PQXDH.compromiseIK.reachability hok
    have hn : (Step.compromiseIK p idx).next tr = ((DY.Libsignal.PQXDH.compromiseIK p idx).run tr).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.compromiseIK.reachability (p, idx) tr
    dsimp only [DY.Libsignal.PQXDH.compromiseIK.reachability] at hrun; unfold DY.Libsignal.PQXDH.compromiseIK at hrun hn
    obtain ⟨sk, h1, h2, htr⟩ := run_bind_some hrun; have hk := run_getKey_some h1; rw [hk.2] at h2 htr
    trk_step_eq h2 htr (run_logEvent_eq _ tr)
    exact ⟨p, idx, .identity, sk, _, (fun h => by cases h), hk.1, Or.inl rfl, by rw [hn, htr, (run_sendMessage_eq sk _).2]⟩
  · obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.PQXDH.compromiseSPK.reachability hok
    have hn : (Step.compromiseSPK b idx).next tr = ((DY.Libsignal.PQXDH.compromiseSPK b idx).run tr).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.compromiseSPK.reachability (b, idx) tr
    dsimp only [DY.Libsignal.PQXDH.compromiseSPK.reachability] at hrun; unfold DY.Libsignal.PQXDH.compromiseSPK at hrun hn
    obtain ⟨sk, h1, h2, htr⟩ := run_bind_some hrun; have hk := run_getKey_some h1; rw [hk.2] at h2 htr
    trk_step_eq h2 htr (run_logEvent_eq _ tr)
    exact ⟨b, idx, .signedPrekey, sk, _, (fun h => by cases h), hk.1, Or.inr (Or.inl rfl),
      by rw [hn, htr, (run_sendMessage_eq sk _).2]⟩
  · obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.PQXDH.compromiseOPK.reachability hok
    have hn : (Step.compromiseOPK b idx).next tr = ((DY.Libsignal.PQXDH.compromiseOPK b idx).run tr).2.val :=
      stepIn_next_eq DY.Libsignal.PQXDH.compromiseOPK.reachability (b, idx) tr
    dsimp only [DY.Libsignal.PQXDH.compromiseOPK.reachability] at hrun; unfold DY.Libsignal.PQXDH.compromiseOPK at hrun hn
    obtain ⟨sk, h1, h2, htr⟩ := run_bind_some hrun; have hk := run_getKey_some h1; rw [hk.2] at h2 htr
    trk_bind _ hg h2 htr run_pqGuardTrace_some; trk_step_eq h2 htr (run_logEvent_eq _ tr)
    exact ⟨b, idx, .oneTimePrekey, sk, _, (fun h => by cases h), hk.1, Or.inr (Or.inr rfl),
      by rw [hn, htr, (run_sendMessage_eq sk _).2]⟩

theorem aliceStart_exact_shape {a b : Participant} {idStateIdx regIdxB : Nat} {hb : BundleHandles}
    {tr_k : ExecTrace} (hok : (Step.aliceStart a b idStateIdx regIdxB hb).ok tr_k = true) :
    ∃ (ikASk ikB vkB spk spkSig pqpk pqSig : DY.Bytes) (opk : Option DY.Bytes) (honB : Bool)
      (doneIdx : Nat),
      tr_k.getLocalStateAt PQXDHState idStateIdx = some ⟨a, { kind := .identity, sk := ikASk }⟩ ∧
      tr_k.getEventAt PQXDHEvent regIdxB = some (.IdentityRegistered b ikB vkB honB) ∧
      tr_k.getMessageSentAt hb.spk = some spk ∧
      tr_k.getMessageSentAt hb.spkSig = some spkSig ∧
      tr_k.getMessageSentAt hb.pqpk = some pqpk ∧
      tr_k.getMessageSentAt hb.pqpkSig = some pqSig ∧
      DY.Signature.verify vkB (encodeEC spk) spkSig = true ∧
      DY.Signature.verify vkB (encodeKEM pqpk) pqSig = true ∧
      (∀ p, opk = some p → ∃ oi, hb.opk = some oi ∧ tr_k.getMessageSentAt oi = some p) ∧
      let ek := DY.DiffieHellman.dhPk (randTerm tr_k.length 32)
      let (ct, keys) := aliceAgreement ikASk (randTerm tr_k.length 32) ikB spk pqpk opk
        (randTerm (tr_k.length + 1) 32)
      let stA := initAliceState b (serializedIk (DY.DiffieHellman.dhPk ikASk)) (serializedIk ikB)
        (randTerm (tr_k.length + 2) 32) spk keys.rk keys.ck keys.pqr
      (Step.aliceStart a b idStateIdx regIdxB hb).next tr_k =
        (((((((((tr_k.append (RndE 32)).append (RndE 32)).append (RndE 32)).append
          (NetE ek)).append (NetE ct)).append
          (EvE (.AliceDone a b (DY.DiffieHellman.dhPk ikASk) ikB spk pqpk opk ek ct keys))).append
          (TREvE (.InitSession a b (DY.DiffieHellman.dhPk (randTerm (tr_k.length + 2) 32)) spk))).append
          (CEvE (.HandshakeSession (stA.sessionInfo a) doneIdx))).append (TRStE a stA)) := by
  obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.Composed.aliceStart.reachability hok
  rw [show (Step.aliceStart a b idStateIdx regIdxB hb).next tr_k =
      ((aliceStart a b idStateIdx regIdxB hb).run tr_k).2.val from
    stepIn_next_eq DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, hb) tr_k]
  dsimp only [DY.Libsignal.Composed.aliceStart.reachability] at hrun; unfold aliceStart at hrun ⊢
  obtain ⟨o, h1, h2, htr1⟩ := run_bind_some hrun; unfold aliceHandshake at h1
  obtain ⟨ikASk, ha1, ha2, hta⟩ := run_bind_some h1
  have hikA := run_getKey_some ha1; rw [hikA.2] at ha2 hta
  trk_bind ⟨ikB, vkB⟩ hikB ha2 hta run_lookupIdentity_some
  trk_bind spk hspk ha2 hta run_receiveMessage_some
  trk_bind spkSig hssig ha2 hta run_receiveMessage_some
  trk_bind pqpk hpq ha2 hta run_receiveMessage_some
  trk_bind pqSig hpqsig ha2 hta run_receiveMessage_some
  trk_bind _ hver1 ha2 hta run_guard_some
  trk_bind _ hver2 ha2 hta run_guard_some
  have ⟨opk, hopk, ha14, hta⟩ : ∃ opk : Option DY.Bytes,
      (∀ p, opk = some p → ∃ oi, hb.opk = some oi ∧ tr_k.getMessageSentAt oi = some p) ∧
      ((do let ek ← DY.Random.genRand 32; guard (!DY.X25519.x25519LowOrder spk)
           guard (opk.all fun o => !DY.X25519.x25519LowOrder o); let entropy ← DY.Random.genRand 32
           let (ct, keys) := aliceAgreement ikASk ek ikB spk pqpk opk entropy
           pure ({ ikA := DY.DiffieHellman.dhPk ikASk, ikB, spk, pqpk, opk,
                   ek := DY.DiffieHellman.dhPk ek, ct, keys } :
             DY.Libsignal.PQXDH.AliceHandshakeOut)).run tr_k).1 = some o ∧
      ((aliceHandshake a b idStateIdx regIdxB hb).run tr_k).2.val =
      ((do let ek ← DY.Random.genRand 32; guard (!DY.X25519.x25519LowOrder spk)
           guard (opk.all fun o => !DY.X25519.x25519LowOrder o); let entropy ← DY.Random.genRand 32
           let (ct, keys) := aliceAgreement ikASk ek ikB spk pqpk opk entropy
           pure ({ ikA := DY.DiffieHellman.dhPk ikASk, ikB, spk, pqpk, opk,
                   ek := DY.DiffieHellman.dhPk ek, ct, keys } :
             DY.Libsignal.PQXDH.AliceHandshakeOut)).run tr_k).2.val := by
    unfold aliceHandshake
    cases hopk_hb : hb.opk with
    | none => rw [hopk_hb] at ha2 hta; exact ⟨none, (fun _ h => by cases h), ha2, hta⟩
    | some oi =>
      rw [hopk_hb] at ha2 hta
      obtain ⟨m, hm1, hm2, htm⟩ := run_bind_some ha2
      have hrm := run_receiveMessage_some hm1; rw [hrm.2] at hm2 htm
      exact ⟨some m, (fun p hp => by injection hp with h'; subst h'; exact ⟨oi, rfl, hrm.1⟩),
        hm2, hta.trans htm⟩
  obtain ⟨ek, ha15, ha16, hta8⟩ := run_bind_some ha14
  have hek := run_genRand_eq 32 tr_k
  rw [hek.1] at ha15; injection ha15 with hek_eq; subst hek_eq; rw [hek.2] at ha16 hta8
  have hta := hta.trans hta8
  trk_bind _ hlo1 ha16 hta run_guard_some
  trk_bind _ hlo2 ha16 hta run_guard_some
  obtain ⟨entropy, ha21, ha22, hta11⟩ := run_bind_some ha16
  have hent := run_genRand_eq 32 (tr_k.append (RndE 32))
  rw [hent.1] at ha21; injection ha21 with hent_eq; subst hent_eq; rw [hent.2] at ha22 hta11
  simp only [DY.Traceful.run_pure, Option.some.injEq] at ha22 hta11; subst ha22
  rw [hta.trans hta11] at h2 htr1
  set tr2 := (tr_k.append (RndE 32)).append (RndE 32)
  obtain ⟨dhs, h3, h2, htr2⟩ := run_bind_some h2
  have hdhs := run_genRand_eq 32 tr2
  rw [hdhs.1] at h3; injection h3 with hdhs_eq; subst hdhs_eq; rw [hdhs.2] at h2 htr2
  have htr1 := htr1.trans htr2
  trk_step_eq h2 htr1 (run_sendMessage_eq _ _)
  trk_step_eq h2 htr1 (run_sendMessage_eq _ _)
  obtain ⟨doneIdx, _, h2, htr_tl⟩ := run_bind_some h2
  rw [(run_traceLength_eq _).2] at h2 htr_tl; have htr1 := htr1.trans htr_tl
  trk_step_eq h2 htr1 (run_logEvent_eq _ _)
  trk_step_eq h2 htr1 (run_logEvent_eq _ _)
  trk_step_eq h2 htr1 (run_logEvent_eq _ _)
  rw [(run_storeLocalState_eq (S := TRState) _ _ _).2] at htr1
  rw [append_length, show tr2.length = tr_k.length + 2 by simp [tr2]] at htr1
  obtain ⟨honB, hregB⟩ := hikB.1
  exact ⟨ikASk, ikB, vkB, spk, spkSig, pqpk, pqSig, opk, honB, doneIdx,
    hikA.1, hregB, hspk.1, hssig.1, hpq.1, hpqsig.1, hver1.1, hver2.1, hopk, htr1⟩

theorem aliceStart_run_shape {a b : Participant} {idStateIdx regIdxB : Nat} {hb : BundleHandles}
    {tr_k : ExecTrace} (hok : (Step.aliceStart a b idStateIdx regIdxB hb).ok tr_k = true) :
    ∃ (ikASk ikB vkB spk spkSig pqpk pqSig : DY.Bytes) (opk : Option DY.Bytes) (honB : Bool)
      (ev1 : PQXDHEvent) (ev2 : TREvent) (ev3 : ComposedEvent),
      (∀ q ikPk vk hon, ev1 ≠ .IdentityRegistered q ikPk vk hon) ∧
      (∀ s pk n seed rIdx srcIdx, ev2 ≠ .SkippedKeyStored s pk n seed rIdx srcIdx) ∧
      tr_k.getLocalStateAt PQXDHState idStateIdx = some ⟨a, { kind := .identity, sk := ikASk }⟩ ∧
      tr_k.getEventAt PQXDHEvent regIdxB = some (.IdentityRegistered b ikB vkB honB) ∧
      tr_k.getMessageSentAt hb.spk = some spk ∧
      tr_k.getMessageSentAt hb.spkSig = some spkSig ∧
      tr_k.getMessageSentAt hb.pqpk = some pqpk ∧
      tr_k.getMessageSentAt hb.pqpkSig = some pqSig ∧
      DY.Signature.verify vkB (encodeEC spk) spkSig = true ∧
      DY.Signature.verify vkB (encodeKEM pqpk) pqSig = true ∧
      (∀ p, opk = some p → ∃ oi, hb.opk = some oi ∧ tr_k.getMessageSentAt oi = some p) ∧
      let (ct, keys) := aliceAgreement ikASk (randTerm tr_k.length 32) ikB spk pqpk opk
        (randTerm (tr_k.length + 1) 32)
      let stA := initAliceState b (serializedIk (DY.DiffieHellman.dhPk ikASk)) (serializedIk ikB)
        (randTerm (tr_k.length + 2) 32) spk keys.rk keys.ck keys.pqr
      (Step.aliceStart a b idStateIdx regIdxB hb).next tr_k =
        (((((((((tr_k.append (RndE 32)).append (RndE 32)).append (RndE 32)).append
          (NetE (DY.DiffieHellman.dhPk (randTerm tr_k.length 32)))).append (NetE ct)).append
          (EvE ev1)).append (TREvE ev2)).append (CEvE ev3)).append (TRStE a stA)) := by
  obtain ⟨ikA, ikB, vkB, spk, spkSig, pqpk, pqSig, opk, honB, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    aliceStart_exact_shape hok
  exact ⟨ikA, ikB, vkB, spk, spkSig, pqpk, pqSig, opk, honB, _, _, _,
    (fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem bobStart_run_shape {b a : Participant} {kh : BobKeyHandles} {regA : Nat}
    {mh : PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32} {tr0 : ExecTrace}
    (hok : (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).ok tr0 = true) :
    ∃ (ikB spk pqsk ikA vkA ek ct raw : DY.Bytes) (opkSk : Option DY.Bytes) (hon : Bool)
      (o : DY.Libsignal.PQXDH.BobHandshakeOut) (msg : TRSignalMsg) (pending : PendingDecrypt)
      (trO : ExecTrace) (doneIdx : Nat),
      tr0.getLocalStateAt PQXDHState kh.ik = some ⟨b, { kind := .identity, sk := ikB }⟩ ∧
      tr0.getLocalStateAt PQXDHState kh.spk = some ⟨b, { kind := .signedPrekey, sk := spk }⟩ ∧
      tr0.getLocalStateAt PQXDHState kh.pqspk = some ⟨b, { kind := .pqPrekey, sk := pqsk }⟩ ∧
      ((getKey b kh.pqspk .pqPrekey).run tr0).1 = some pqsk ∧
      (∀ i, kh.opk = some i → ∃ s, opkSk = some s ∧
        tr0.getLocalStateAt PQXDHState i = some ⟨b, { kind := .oneTimePrekey, sk := s }⟩ ∧
        ((getKey b i .oneTimePrekey).run tr0).1 = some s) ∧
      (kh.opk = none → opkSk = none) ∧
      tr0.getEventAt PQXDHEvent regA = some (.IdentityRegistered a ikA vkA hon) ∧
      tr0.getMessageSentAt mh.ek = some ek ∧ tr0.getMessageSentAt mh.ct = some ct ∧
      tr0.getMessageSentAt mh.msg = some raw ∧ parseTrSignalMsg raw = some msg ∧
      bobAgreement ikB spk pqsk opkSk ikA ek ct = some o.keys ∧
      o = { ikB := DY.DiffieHellman.dhPk ikB, ikA, spk := DY.DiffieHellman.dhPk spk,
            pqpk := DY.PQKem.kemPk pqsk, opk := opkSk.map DY.DiffieHellman.dhPk,
            ek, ct, spkSk := spk, keys := o.keys } ∧
      let st0 := initBobState a (serializedIk o.ikB) (serializedIk o.ikA) o.spkSk msg.ratchetKey
        o.keys.rk o.keys.ck o.keys.pqr
      ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr0).1 = some pending ∧
      (let trD := ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr0).2.val
       trO = match o.opk with | none => trD | some pk => trD.append (EvE (.OPKUsed b pk))) ∧
      (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr0 =
        ((pending.commit b).run
          ((((pending.logRatchet b).run
            (trO.append (EvE (.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys)))).2.val).append
            (CEvE (.HandshakeSession (pending.st.sessionInfo b) doneIdx)))).2.val := by
  obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.Composed.bobStart.reachability hok
  have hn : (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr0 =
      ((bobStart b a kh regA mh pqIdx spqrMsgIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regA, mh, pqIdx, spqrMsgIdx) tr0
  dsimp only [DY.Libsignal.Composed.bobStart.reachability] at hrun; unfold bobStart at hrun hn
  obtain ⟨o, hhs, hrest, htr1⟩ := run_bind_some hrun
  obtain ⟨ikB, spk, pqsk, ikA, vkA, ek, ct, opkSk, hon, hhs_tr, hikB, hspk, hpq, hgkPq,
      hopk_s, hopk_n, hregA, hek, hct, hbag, ho_eq⟩ :
      ∃ (ikB spk pqsk ikA vkA ek ct : DY.Bytes) (opkSk : Option DY.Bytes) (hon : Bool),
        ((bobHandshake b a kh regA mh.ek mh.ct).run tr0).2.val = tr0 ∧
        tr0.getLocalStateAt PQXDHState kh.ik = some ⟨b, { kind := .identity, sk := ikB }⟩ ∧
        tr0.getLocalStateAt PQXDHState kh.spk = some ⟨b, { kind := .signedPrekey, sk := spk }⟩ ∧
        tr0.getLocalStateAt PQXDHState kh.pqspk = some ⟨b, { kind := .pqPrekey, sk := pqsk }⟩ ∧
        ((getKey b kh.pqspk .pqPrekey).run tr0).1 = some pqsk ∧
        (∀ i, kh.opk = some i → ∃ s, opkSk = some s ∧
          tr0.getLocalStateAt PQXDHState i = some ⟨b, { kind := .oneTimePrekey, sk := s }⟩ ∧
          ((getKey b i .oneTimePrekey).run tr0).1 = some s) ∧
        (kh.opk = none → opkSk = none) ∧
        tr0.getEventAt PQXDHEvent regA = some (.IdentityRegistered a ikA vkA hon) ∧
        tr0.getMessageSentAt mh.ek = some ek ∧ tr0.getMessageSentAt mh.ct = some ct ∧
        bobAgreement ikB spk pqsk opkSk ikA ek ct = some o.keys ∧
        o = { ikB := DY.DiffieHellman.dhPk ikB, ikA, spk := DY.DiffieHellman.dhPk spk,
              pqpk := DY.PQKem.kemPk pqsk, opk := opkSk.map DY.DiffieHellman.dhPk,
              ek, ct, spkSk := spk, keys := o.keys } := by
    unfold bobHandshake at hhs
    obtain ⟨ikB, h1, h2, htb⟩ := run_bind_some hhs; have hikB := run_getKey_some h1; rw [hikB.2] at h2 htb
    trk_bind spk hspk h2 htb run_getKey_some
    obtain ⟨pqsk, h5, h2, ht3⟩ := run_bind_some h2; have hpq := run_getKey_some h5; rw [hpq.2] at h2 ht3
    have htb := htb.trans ht3
    have htail_b : ∀ (opkSk : Option DY.Bytes),
        let rest : Traceful DY.Libsignal.PQXDH.BobHandshakeOut := do
          let (ikA, _) ← lookupIdentity a regA; let ek ← DY.Network.receiveMessage mh.ek
          let ct ← DY.Network.receiveMessage mh.ct; guard (DY.X25519.isCanonicalKey ek)
          let some keys := bobAgreement ikB spk pqsk opkSk ikA ek ct | failure
          pure (DY.Libsignal.PQXDH.BobHandshakeOut.mk (DY.DiffieHellman.dhPk ikB) ikA
            (DY.DiffieHellman.dhPk spk) (DY.PQKem.kemPk pqsk) (opkSk.map DY.DiffieHellman.dhPk)
            ek ct spk keys)
        (rest.run tr0).1 = some o →
        ∃ (ikA vkA ek ct : DY.Bytes) (hon : Bool),
          (rest.run tr0).2.val = tr0 ∧
          tr0.getEventAt PQXDHEvent regA = some (.IdentityRegistered a ikA vkA hon) ∧
          tr0.getMessageSentAt mh.ek = some ek ∧ tr0.getMessageSentAt mh.ct = some ct ∧
          bobAgreement ikB spk pqsk opkSk ikA ek ct = some o.keys ∧
          o = { ikB := DY.DiffieHellman.dhPk ikB, ikA, spk := DY.DiffieHellman.dhPk spk,
                pqpk := DY.PQKem.kemPk pqsk, opk := opkSk.map DY.DiffieHellman.dhPk,
                ek, ct, spkSk := spk, keys := o.keys } := by
      intro opkSk rest h8
      obtain ⟨⟨ikA, vkA⟩, h9, h10, ht5⟩ := run_bind_some h8
      obtain ⟨⟨hon, hEvAt⟩, htr_id⟩ := run_lookupIdentity_some h9; rw [htr_id] at h10 ht5
      trk_bind ek hEk h10 ht5 run_receiveMessage_some
      trk_bind ct hCt h10 ht5 run_receiveMessage_some
      trk_bind _ hcan h10 ht5 run_guard_some
      unfold bobAgreement at h10; rw [show (pure _ : Option HandshakeKeys) = some _ from rfl] at h10
      dsimp only at h10; rw [DY.Traceful.run_pure] at h10; injection h10 with h10'; subst h10'
      exact ⟨ikA, vkA, ek, ct, hon,
        by rw [ht5]; unfold bobAgreement; rw [show (pure _ : Option HandshakeKeys) = some _ from rfl]
           dsimp only; rw [DY.Traceful.run_pure],
        hEvAt, hEk.1, hCt.1, rfl, rfl⟩
    cases hko : kh.opk with
    | none =>
      simp only [hko] at h2; rw [run_pure_bind] at h2
      obtain ⟨ikA, vkA, ek, ct, hon, htr_b, hEvAt, hEkNet, hCtNet, hbag, ho_eq⟩ := htail_b none h2
      refine ⟨ikB, spk, pqsk, ikA, vkA, ek, ct, none, hon, ?_, hikB.1, hspk.1, hpq.1, h5,
        (fun _ h => by cases h), (fun _ => rfl), hEvAt, hEkNet, hCtNet, hbag, ho_eq⟩
      unfold bobHandshake; rw [htb]; simp only [hko]; rw [run_pure_bind]; exact htr_b
    | some i =>
      simp only [hko] at h2; obtain ⟨x, hx, h7, htx⟩ := run_bind_some h2
      obtain ⟨hStOpk, htrx⟩ := run_getKey_some hx; rw [htrx, run_pure_bind] at h7
      obtain ⟨ikA, vkA, ek, ct, hon, htr_b, hEvAt, hEkNet, hCtNet, hbag, ho_eq⟩ := htail_b (some x) h7
      refine ⟨ikB, spk, pqsk, ikA, vkA, ek, ct, some x, hon, ?_, hikB.1, hspk.1, hpq.1, h5,
        (fun i' hi' => by injection hi' with he; subst he; exact ⟨x, rfl, hStOpk, hx⟩),
        (fun h => by cases h), hEvAt, hEkNet, hCtNet, hbag, ho_eq⟩
      unfold bobHandshake; rw [htb]; simp only [hko]; rw [htx, htrx, run_pure_bind]; exact htr_b
  rw [hhs_tr] at hrest htr1
  trk_bind msg hrm hrest htr1 run_receiveSignalMsg_some
  obtain ⟨raw, hrawNet, hp_msg, _⟩ := hrm.1
  obtain ⟨pending, hdec, hrest3, htr3⟩ := run_bind_some hrest; have htr1 := htr1.trans htr3
  set st0 := initBobState a (serializedIk o.ikB) (serializedIk o.ikA) o.spkSk msg.ratchetKey
    o.keys.rk o.keys.ck o.keys.pqr
  set trD := ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr0).2.val
  have htail : ∀ (trO : ExecTrace) (hro : ((do
        let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
        DY.ProtocolEvent.logEvent (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys)
        pending.logRatchet b
        DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) doneIdx)
        pending.commit b : Traceful Nat).run trO).1.isSome = true),
      ∃ doneIdx,
        ((do
          let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
          DY.ProtocolEvent.logEvent (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys)
          pending.logRatchet b
          DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) doneIdx)
          pending.commit b : Traceful Nat).run trO).2.val =
        ((pending.commit b).run
          ((((pending.logRatchet b).run
            (trO.append (EvE (.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys)))).2.val).append
            (CEvE (.HandshakeSession (pending.st.sessionInfo b) doneIdx)))).2.val := by
    intro trO hro; obtain ⟨_, hro'⟩ := Option.isSome_iff_exists.mp hro
    obtain ⟨l, _, h5, ht5⟩ := run_bind_some hro'; rw [(run_traceLength_eq trO).2] at h5 ht5
    trk_step_eq h5 ht5 (run_logEvent_eq _ trO)
    obtain ⟨_, _, h7, ht7⟩ := run_bind_some h5; have ht5 := ht5.trans ht7
    trk_step_eq h7 ht5 (run_logEvent_eq _ _)
    exact ⟨l, ht5⟩
  cases hop : o.opk with
  | none =>
    simp only [hop] at hrest3
    obtain ⟨doneIdx, hfin⟩ := htail trD (by rw [hop, hrest3]; rfl); rw [hop] at hfin
    refine ⟨ikB, spk, pqsk, ikA, vkA, ek, ct, raw, opkSk, hon, o, msg, pending, trD, doneIdx,
      hikB, hspk, hpq, hgkPq, hopk_s, hopk_n, hregA, hek, hct, hrawNet, hp_msg, hbag, ho_eq,
      hdec, by rw [hop], ?_⟩
    rw [hn, htr1]; simp only [hop]; rw [hfin, hop]
  | some pk =>
    simp only [hop] at hrest3
    obtain ⟨_, hg, h3', ht_opk⟩ := run_bind_some hrest3; rw [(run_guardTrace_some hg).2] at h3' ht_opk
    trk_step_eq h3' ht_opk (run_logEvent_eq (PQXDHEvent.OPKUsed b pk) trD)
    obtain ⟨doneIdx, hfin⟩ := htail (trD.append (EvE (.OPKUsed b pk))) (by rw [hop, h3']; rfl); rw [hop] at hfin
    refine ⟨ikB, spk, pqsk, ikA, vkA, ek, ct, raw, opkSk, hon, o, msg, pending,
      trD.append (EvE (.OPKUsed b pk)), doneIdx, hikB, hspk, hpq, hgkPq, hopk_s, hopk_n,
      hregA, hek, hct, hrawNet, hp_msg, hbag, ho_eq, hdec, by rw [hop], ?_⟩
    rw [hn, htr1]; simp only [hop]; rw [ht_opk, hfin, hop]

theorem messageEncrypt_run_shape {me : Participant} {stateIdx coinsLen pqIdx : Nat}
    {tr0 : ExecTrace} (hok : (Step.messageEncrypt me stateIdx coinsLen pqIdx).ok tr0 = true) :
    ∃ (st : TRState) (pqSalt : DY.Bytes),
      let m := randTerm tr0.length 32
      let coins := randTerm (tr0.append (RndE 32)).length coinsLen
      let spqrOut := DY.Spqr.spqrSend st.spqr coins
      let ckOut := kdfCk st.cks
      let tr3 := ((tr0.append (RndE 32)).append (RndE coinsLen)).append (NetE spqrOut.2.1)
      let keys := trMsgKeys pqSalt ckOut.2
      let w := trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn
        (DY.SymEnc.symEnc keys.cipherKey keys.iv m) spqrOut.2.2
      let mac := computeMac keys.macKey st.myIk st.peerIk w
      let stNew : TRState := { st with cks := ckOut.1, ns := st.ns + 1, spqr := spqrOut.1 }
      tr0.getLocalStateAt TRState stateIdx = some ⟨me, st⟩ ∧
      tr3.getMessageSentAt pqIdx = some pqSalt ∧
      (Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr0 =
        ((((tr3.append (TREvE (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns m))).append
          (TREvE (.MessageKey (st.sessionInfo me) .sender ckOut.2 pqSalt st.ns st.rIdx stateIdx))).append
          (TRStE me stNew)).append (NetE (DY.Concat.concat w mac))) := by
  obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.TripleRatchet.messageEncrypt.reachability hok
  have hn : (Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr0 =
      ((messageEncrypt me stateIdx coinsLen pqIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) tr0
  dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability] at hrun; unfold messageEncrypt at hrun hn
  obtain ⟨st, h1, h2, htr⟩ := run_bind_some hrun; have hSt := run_getLocalState_some h1; rw [hSt.2] at h2 htr
  trk_bind _ hgd h2 htr run_guard_some
  obtain ⟨m, h5, h2, ht3⟩ := run_bind_some h2; have hgr1 := run_genRand_eq 32 tr0
  rw [hgr1.1] at h5; injection h5 with hm; subst hm; rw [hgr1.2] at h2 ht3; have htr := htr.trans ht3
  obtain ⟨coins, h7, h2, ht4⟩ := run_bind_some h2; have hgr2 := run_genRand_eq coinsLen (tr0.append (RndE 32))
  rw [hgr2.1] at h7; injection h7 with hc; subst hc; rw [hgr2.2] at h2 ht4; have htr := htr.trans ht4
  set coins0 := randTerm (tr0.append (RndE 32)).length coinsLen
  rw [show DY.Spqr.spqrSend st.spqr coins0 =
      ((DY.Spqr.spqrSend st.spqr coins0).1, (DY.Spqr.spqrSend st.spqr coins0).2.1,
       (DY.Spqr.spqrSend st.spqr coins0).2.2) from rfl,
    show kdfCk st.cks = ((kdfCk st.cks).1, (kdfCk st.cks).2) from rfl] at h2 htr
  dsimp only at h2 htr
  trk_step_eq h2 htr (run_sendMessage_eq _ ((tr0.append (RndE 32)).append (RndE coinsLen)))
  trk_bind pqSalt hpq h2 htr run_receiveMessage_some
  trk_step_eq h2 htr (run_logEvent_eq _ _)
  obtain ⟨_, _, _, ht8⟩ := run_bind_some h2
  set stNew0 : TRState := { st with cks := (kdfCk st.cks).1, ns := st.ns + 1,
                                    spqr := (DY.Spqr.spqrSend st.spqr coins0).1 }
  refine ⟨st, pqSalt, hSt.1, hpq.1, ?_⟩
  rw [hn, htr, ht8, (run_sendMessage_eq _ _).2]; unfold logMessageKeyAndStore
  rw [run_bind_tr_eq (run_logEvent_eq _ _).1 (run_logEvent_eq _ _).2, (run_storeLocalState_eq me stNew0 _).2]

theorem messageDecrypt_run_shape {me : Participant} {stateIdx msgIdx pqIdx : Nat}
    {spqrMsgIdx : UInt32} {tr0 : ExecTrace}
    (hok : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).ok tr0 = true) :
    ∃ (st : TRState) (raw : DY.Bytes) (msg : TRSignalMsg) (pending : PendingDecrypt),
      tr0.getLocalStateAt TRState stateIdx = some ⟨me, st⟩ ∧
      tr0.getMessageSentAt msgIdx = some raw ∧ parseTrSignalMsg raw = some msg ∧
      ((decryptInMemory st msg pqIdx spqrMsgIdx).run tr0).1 = some pending ∧
      (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr0 =
        ((pending.commit me (some stateIdx)).run
          (((pending.logRatchet me).run
            ((decryptInMemory st msg pqIdx spqrMsgIdx).run tr0).2.val).2.val)).2.val := by
  obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.TripleRatchet.messageDecrypt.reachability hok
  have hn : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr0 =
      ((messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr0
  dsimp only [DY.Libsignal.TripleRatchet.messageDecrypt.reachability] at hrun; unfold messageDecrypt at hrun hn
  obtain ⟨st, h1, h2, htr⟩ := run_bind_some hrun; have hSt := run_getLocalState_some h1; rw [hSt.2] at h2 htr
  trk_bind msg hrm h2 htr run_receiveSignalMsg_some
  obtain ⟨raw, hrawNet, hp_msg, _⟩ := hrm.1
  obtain ⟨pending, hdec, h5, ht3⟩ := run_bind_some h2; obtain ⟨_, _, _, ht4⟩ := run_bind_some h5
  exact ⟨st, raw, msg, pending, hSt.1, hrawNet, hp_msg, hdec, by rw [hn, htr, ht3, ht4]⟩

theorem messageDecryptSkipped_run_shape {me : Participant}
    {stateIdx msgIdx skIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {tr0 : ExecTrace}
    (hok : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).ok tr0 = true) :
    ∃ (st : TRState) (raw : DY.Bytes) (msg : TRSignalMsg) (s : SessionInfo)
      (pk seed pqSalt pt spqr' key : DY.Bytes) (n : UInt32) (rIdx srcIdx : Nat),
      tr0.getLocalStateAt TRState stateIdx = some ⟨me, st⟩ ∧
      tr0.getMessageSentAt msgIdx = some raw ∧ parseTrSignalMsg raw = some msg ∧
      tr0.getEventAt TREvent skIdx = some (.SkippedKeyStored s pk n seed rIdx srcIdx) ∧
      pk = msg.ratchetKey ∧
      DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) ∧
      msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire ∧
      (DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
        msg.ciphertext : Option DY.Bytes) = some pt ∧
      (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next tr0 =
        (((((tr0.append (NetE key)).append (TREvE (.SkippedKeyUsed s skIdx))).append
          (TREvE (.Received me st.peer pk n pt))).append
          (TREvE (.MessageKey s .receiver seed pqSalt n rIdx stateIdx))).append
          (TRStE me { st with spqr := spqr' })) := by
  obtain ⟨_, hrun⟩ := stepIn_ok_exists DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability hok
  have hn : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next tr0 =
      ((messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability
      (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr0
  dsimp only [DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability] at hrun
  unfold messageDecryptSkipped at hrun hn
  obtain ⟨st, h1, h2, htr⟩ := run_bind_some hrun; have hSt := run_getLocalState_some h1; rw [hSt.2] at h2 htr
  trk_bind msg hrm h2 htr run_receiveSignalMsg_some; obtain ⟨raw, hrawNet, hp_msg, _⟩ := hrm.1
  trk_bind evSk hge h2 htr run_getEntry_trEv_some
  cases hev : evSk.ev with
  | SkippedKeyStored s pk n seed rIdx srcIdx =>
    simp only [hev] at h2
    obtain ⟨_, h7, h2, ht4⟩ := run_bind_some h2; obtain ⟨hgd, htr_g1⟩ := run_guard_some h7; rw [htr_g1] at h2 ht4
    trk_bind _ hgt h2 ht4 run_guardTrace_some
    cases hsp : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with
    | none => simp [hsp, DY.Traceful.run_failure] at h2
    | some sk =>
      rcases sk with ⟨spqr', key⟩; simp only [hsp] at h2
      obtain ⟨_, _, h2, ht6⟩ := run_bind_some h2; rw [(run_sendMessage_eq key tr0).2] at h2 ht6
      trk_bind pqSalt hpqs h2 ht6 run_receiveMessage_some
      obtain ⟨pt, h15, h2, ht8⟩ := run_bind_some h2
      obtain ⟨htr_vmd, hmac, hdec⟩ := run_verifyMacAndDecrypt_props h15; rw [htr_vmd] at h2 ht8
      have ht6 := ht6.trans ht8
      trk_step_eq h2 ht6 (run_logEvent_eq (TREvent.SkippedKeyUsed s skIdx) _)
      trk_step_eq h2 ht6 (run_logEvent_eq (TREvent.Received me st.peer pk n pt) _)
      refine ⟨st, raw, msg, s, pk, seed, pqSalt, pt, spqr', key, n, rIdx, srcIdx, hSt.1, hrawNet, hp_msg,
        by simp [hge.1, hev], hgd.2.1, hsp, hmac, hdec, ?_⟩
      rw [hn, htr]; simp only [hev]; rw [ht4]; simp only [hsp]; rw [ht6]; unfold logMessageKeyAndStore
      rw [run_bind_tr_eq (run_logEvent_eq _ _).1 (run_logEvent_eq _ _).2]
      exact (run_storeLocalState_eq me { st with spqr := spqr' } _).2
  | _ => simp only [hev, DY.Traceful.run_failure] at h2; cases h2

theorem aliceStart_newRandoms {a b : Participant} {idStateIdx regIdxB : Nat}
    {hb : BundleHandles} {tr_k : ExecTrace}
    (hok : (Step.aliceStart a b idStateIdx regIdxB hb).ok tr_k = true) :
    (newRandoms tr_k ((Step.aliceStart a b idStateIdx regIdxB hb).next tr_k)).map (·.1) =
      [randTerm tr_k.length 32, randTerm (tr_k.length + 1) 32, randTerm (tr_k.length + 2) 32] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htrN'_eq⟩ :=
    aliceStart_run_shape hok
  set trN' := (Step.aliceStart a b idStateIdx regIdxB hb).next tr_k
  have hlen : trN'.length = tr_k.length + 9 := by rw [htrN'_eq]; simp
  have hat_some : ∀ d, d < 3 →
      (trN'.at? (tr_k.length + d) : Option DY.Random.ExecEntryT) = some (RndE 32) := fun d hd => by
    rw [htrN'_eq]; have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases this with rfl | rfl | rfl <;>
      (repeat (rw [at?_append_of_lt]; swap; (simp only [append_length]; omega))
       exact Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj _ (RndE 32)
         (by (try simp only [append_length]); try omega) (some (RndE 32)) (by rw [DY.TraceEntryHas.inj_proj_eq]))
  have hat_none : ∀ d, 3 ≤ d → d < 9 →
      (trN'.at? (tr_k.length + d) : Option DY.Random.ExecEntryT) = none := fun d hd1 hd2 => by
    rw [htrN'_eq]; have : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try repeat (rw [at?_append_of_lt]; swap; (simp only [append_length]; omega))) <;>
      exact Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj _ _
        (by (try simp only [append_length]); try omega) (none : Option DY.Random.ExecEntryT) rfl
  unfold newRandoms newIndices; rw [hlen, show tr_k.length + 9 - tr_k.length = 9 by omega]
  have hr9 : List.range' tr_k.length 9 =
      [tr_k.length, tr_k.length + 1, tr_k.length + 2, tr_k.length + 3, tr_k.length + 4,
       tr_k.length + 5, tr_k.length + 6, tr_k.length + 7, tr_k.length + 8] := by simp [List.range']
  rw [hr9]; have h0 := hat_some 0 (by omega); simp only [Nat.add_zero] at h0
  simp [h0, hat_some 1 (by omega), hat_some 2 (by omega), hat_none 3 (by omega) (by omega),
    hat_none 4 (by omega) (by omega), hat_none 5 (by omega) (by omega),
    hat_none 6 (by omega) (by omega), hat_none 7 (by omega) (by omega),
    hat_none 8 (by omega) (by omega), RndE]

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TraceRunKit
