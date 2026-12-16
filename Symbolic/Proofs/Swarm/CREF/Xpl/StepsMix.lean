/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Xpl.Steps -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Quiet and Leak-Free Move Transitions

Establishes session-effect and exposure properties of composed `Move` transitions:
`noSessionEffect_of_vis_nil`, `noSessionEffect_aliceStart_short`, `noSessionEffect_of_no_accept`,
`exposures_nil_of_not_leakKind`, and `xpl_vis_head_kind`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF

cref_open

namespace XplSteps

open TripleRatchet (TREvent TRState)
open PQXDH (PQXDHEvent)
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE PQStE TRStE PQEvE TREvE CEvE Preserves
  bind_bobHandshake_at)
open Symbolic.Proofs.DyWP.CompStepWP (preserves_sendMessage preserves_genRand
  preserves_storeLocalState_tr preserves_logEvent_pq preserves_logEvent_tr preserves_logEvent_c
  preserves_logSkippedKeys_sk preserves_ensureReceiverChain preserves_aliceStart_honest
  preserves_messageEncryptAbort preserves_breakDH preserves_breakKEM)

/-! ## Quiet steps: no session entry from an index on -/

/-- No session entry (stored state, PQXDH / TR / composed event) at index `i` of `t`. -/
@[expose] def XNone (t : ExecTrace) (i : Nat) : Prop :=
  (t.at? i : Option (PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState))) = none ∧
    (t.at? i : Option (ProtocolEvent.ExecEntryT PQXDHEvent)) = none ∧
    (t.at? i : Option (ProtocolEvent.ExecEntryT TREvent)) = none ∧
    (t.at? i : Option (ProtocolEvent.ExecEntryT ComposedEvent)) = none

/-- No session entry in `t` from index `n` on. -/
@[expose] def XQuietFrom (n : Nat) (t : ExecTrace) : Prop := ∀ i, n ≤ i → XNone t i

/-- `x` never adds a session entry. -/
@[expose] def XQuiet {α : Type} (x : Traceful α) : Prop := ∀ tr, XQuietFrom tr.length (x.run tr).2.val

theorem xat?_le_eq {E : Type} [ExecTraceTypes.Has E] {t t' : ExecTrace} (hle : t ≤ t')
    {i : Nat} (hi : i < t.length) : (t'.at? i : Option E) = (t.at? i : Option E) := by
  have hi' : i < t'.length := Nat.lt_of_lt_of_le hi (DY.Trace.length_le _ _ hle)
  simp only [DY.Trace.at?, hi, hi', ↓reduceDIte]
  rw [← DY.Trace.at_le t t' i hi hle]

theorem xnone_of_ge {t : ExecTrace} {i : Nat} (hi : t.length ≤ i) : XNone t i := by
  have hn : ∀ {E : Type} [ExecTraceTypes.Has E], (t.at? i : Option E) = none := fun {E} _ => by
    unfold DY.Trace.at?
    split <;> [omega; rfl]
  exact ⟨hn, hn, hn, hn⟩

theorem xquietFrom_trans {n : Nat} {t t' : ExecTrace} (hle : t ≤ t')
    (h1 : XQuietFrom n t) (h2 : XQuietFrom t.length t') : XQuietFrom n t' := fun i hi => by
  by_cases hlt : i < t.length
  · obtain ⟨a, b, c, d⟩ := h1 i hi
    exact ⟨(xat?_le_eq hle hlt).trans a, (xat?_le_eq hle hlt).trans b,
      (xat?_le_eq hle hlt).trans c, (xat?_le_eq hle hlt).trans d⟩
  · exact h2 i (by omega)

theorem xquietFrom_self (t : ExecTrace) : XQuietFrom t.length t := fun _ hi => xnone_of_ge hi

theorem xquiet_bind {α β : Type} {x : Traceful α} {f : α → Traceful β} (hx : XQuiet x)
    (hf : ∀ a, XQuiet (f a)) : XQuiet (x >>= f) := fun tr => by
  rw [xrun_bind_snd]
  split
  · exact xquietFrom_trans (xrun_le _ _) (hx tr) (hf _ _)
  · exact hx tr

theorem xquiet_of_fix {α : Type} {x : Traceful α} (hx : XFix x) : XQuiet x := fun tr => by
  rw [hx tr]
  exact xquietFrom_self tr

theorem xquietFrom_append {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
    (h1 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState))) = none)
    (h2 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (ProtocolEvent.ExecEntryT PQXDHEvent)) = none)
    (h3 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (ProtocolEvent.ExecEntryT TREvent)) = none)
    (h4 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (ProtocolEvent.ExecEntryT ComposedEvent)) = none) :
    XQuietFrom tr.length (tr.append e) := fun i hi => by
  have hlen : (tr.append e).length = tr.length + 1 := by
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rcases Nat.lt_or_ge tr.length i with hgt | hle
  · exact xnone_of_ge (by omega)
  · obtain rfl : i = tr.length := by omega
    simp only [XNone, DY.Trace.at?, show tr.length < (tr.append e).length by omega,
      ↓reduceDIte, xtrace_append_at_length]
    exact ⟨h1, h2, h3, h4⟩

theorem xquiet_genRand (n : Nat) : XQuiet (DY.Random.genRand n : Traceful DY.Bytes) := fun tr => by
  simp only [DY.Random.genRand_eq_1, DY.Traceful.run_bind, DY.appendEntry_eq_1,
    DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact xquietFrom_append tr (RndE n) rfl rfl rfl rfl

theorem xquiet_sendMessage (b : DY.Bytes) : XQuiet (Network.sendMessage b) := fun tr => by
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact xquietFrom_append tr (NetE b) rfl rfl rfl rfl

theorem xfix_receiveMessage (i : Nat) : XFix (Network.receiveMessage i : Traceful DY.Bytes) := by
  simp only [DY.Network.receiveMessage_eq_1]
  exact xfix_bind (xfix_getEntry _) fun _ => xfix_pure _

theorem xfix_traceLength : XFix TripleRatchet.traceLength :=
  fun _ => by simp only [TripleRatchet.traceLength, DY.Traceful.run_mk]

theorem xfix_guardOnTrace (p : ExecTrace → Bool) : XFix (PQXDH.guardTrace p) :=
  fun _ => by simp only [PQXDH.guardTrace, DY.Traceful.run_mk]

theorem xfix_guardTrace (p : ExecTrace → Bool) : XFix (TripleRatchet.guardTrace p) :=
  fun _ => by simp only [TripleRatchet.guardTrace, DY.Traceful.run_mk]

local macro "xquiet_step" : tactic =>
  `(tactic| first
    | with_reducible refine xquiet_bind ?_ fun _ => ?_
    | with_reducible exact xquiet_genRand _
    | with_reducible exact xquiet_sendMessage _
    | with_reducible exact xquiet_of_fix (xfix_receiveMessage _)
    | with_reducible exact xquiet_of_fix (xfix_getKey _ _ _)
    | with_reducible exact xquiet_of_fix (xfix_getLocalState _ _)
    | with_reducible exact xquiet_of_fix (xfix_getEntry _)
    | with_reducible exact xquiet_of_fix (xfix_guard _)
    | with_reducible exact xquiet_of_fix xfix_traceLength
    | with_reducible exact xquiet_of_fix (xfix_guardOnTrace _)
    | with_reducible exact xquiet_of_fix (xfix_guardTrace _)
    | with_reducible exact xquiet_of_fix (xfix_pure _)
    | with_reducible exact xquiet_of_fix xfix_failure
    | split)

theorem xquiet_receiveSignalMsg (i : Nat) : XQuiet (TripleRatchet.receiveSignalMsg i) := by
  unfold TripleRatchet.receiveSignalMsg
  repeat' xquiet_step

theorem xquiet_ensureReceiverChain (st : TRState) (pk : DY.Bytes) :
    XQuiet (TripleRatchet.ensureReceiverChain st pk) := by
  sym_zeta_simp [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor,
    DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
  repeat' xquiet_step

theorem xquiet_verifyMacAndDecrypt (st : TRState) (msg : TripleRatchet.TRSignalMsg)
    (s seed : DY.Bytes) : XQuiet (TripleRatchet.verifyMacAndDecrypt st msg s seed) := by
  unfold TripleRatchet.verifyMacAndDecrypt
  repeat' xquiet_step
  all_goals
    refine xquiet_of_fix fun _ => ?_
    cases DY.SymEnc.symDec (TripleRatchet.trMsgKeys s seed).cipherKey
      (TripleRatchet.trMsgKeys s seed).iv msg.ciphertext <;>
      simp only [liftM, monadLift, MonadLift.monadLift, DY.Traceful.run_mk]

private theorem xquiet_lookupIdentity (p : Participant) (i : Nat) :
    XQuiet (PQXDH.lookupIdentity p i) := by
  unfold PQXDH.lookupIdentity
  repeat' xquiet_step

theorem xquiet_bobHandshake (b a : Participant) (h : PQXDH.BobKeyHandles) (r e c : Nat) :
    XQuiet (PQXDH.bobHandshake b a h r e c) := by
  unfold PQXDH.bobHandshake
  repeat' (first | with_reducible exact xquiet_lookupIdentity _ _ | xquiet_step)

theorem xquiet_aliceHandshake (a b : Participant) (i r : Nat) (h : PQXDH.BundleHandles) :
    XQuiet (PQXDH.aliceHandshake a b i r h) := by
  unfold PQXDH.aliceHandshake
  repeat' (first | with_reducible exact xquiet_lookupIdentity _ _ | xquiet_step)

/-! ## Quiet until a success event -/

/-- `x` adds no session entry, or reaches `Q`. -/
@[expose] def XMix {α : Type} (Q : Nat → ExecTrace → Prop) (x : Traceful α) : Prop :=
  ∀ tr, XQuietFrom tr.length (x.run tr).2.val ∨ Q tr.length (x.run tr).2.val

@[expose] def QAnti (Q : Nat → ExecTrace → Prop) : Prop := ∀ n n' t, n ≤ n' → Q n' t → Q n t
private def QMono (Q : Nat → ExecTrace → Prop) : Prop := ∀ n t t', t ≤ t' → Q n t → Q n t'

theorem xmix_bind_quiet {α β : Type} {Q : Nat → ExecTrace → Prop} (hQ : QAnti Q)
    {x : Traceful α} {f : α → Traceful β} (hx : XQuiet x) (hf : ∀ a, XMix Q (f a)) :
    XMix Q (x >>= f) := fun tr => by
  rw [xrun_bind_snd]
  split
  · exact (hf _ _).elim (fun h => Or.inl (xquietFrom_trans (xrun_le _ _) (hx tr) h))
      fun h => Or.inr (hQ _ _ _ (DY.Trace.length_le _ _ (xrun_le _ _)) h)
  · exact Or.inl (hx tr)

theorem xmix_bind_fix {α β : Type} {Q : Nat → ExecTrace → Prop} {x : Traceful α}
    {f : α → Traceful β} (hx : XMix Q x) (hf : ∀ a, XFix (f a)) : XMix Q (x >>= f) := fun tr => by
  rw [xrun_bind_snd]
  split
  · rw [hf _ _]
    exact hx tr
  · exact hx tr

/-- `x` always reaches `Q`. -/
@[expose] def XEst {α : Type} (Q : Nat → ExecTrace → Prop) (x : Traceful α) : Prop :=
  ∀ tr, Q tr.length (x.run tr).2.val

theorem xmix_of_est {α : Type} {Q : Nat → ExecTrace → Prop} {x : Traceful α} (h : XEst Q x) :
    XMix Q x := fun tr => Or.inr (h tr)

private theorem xest_bind_left {α β : Type} {Q : Nat → ExecTrace → Prop} (hQ : QMono Q)
    {x : Traceful α} {f : α → Traceful β} (hx : XEst Q x) : XEst Q (x >>= f) := fun tr => by
  rw [xrun_bind_snd]
  split
  · exact hQ _ _ _ (xrun_le _ _) (hx tr)
  · exact hx tr

/-- `x` never fails. -/
@[expose] def XTotal {α : Type} (x : Traceful α) : Prop := ∀ tr, ∃ a, (x.run tr).1 = some a

theorem xtotal_bind {α β : Type} {x : Traceful α} {f : α → Traceful β} (hx : XTotal x)
    (hf : ∀ a, XTotal (f a)) : XTotal (x >>= f) := fun tr => by
  obtain ⟨a, ha⟩ := hx tr
  rw [Traceful.run_bind]
  rcases h : x.run tr with ⟨_ | a', tr1⟩
  · rw [h] at ha; cases ha
  · rw [h] at ha; cases ha; exact hf a tr1.val

theorem xest_bind_total {α β : Type} {Q : Nat → ExecTrace → Prop} (hQ : QAnti Q)
    {x : Traceful α} {f : α → Traceful β} (hx : XTotal x) (hf : ∀ a, XEst Q (f a)) :
    XEst Q (x >>= f) := fun tr => by
  obtain ⟨a, ha⟩ := hx tr
  rw [xrun_bind_snd, ha]
  exact hQ _ _ _ (DY.Trace.length_le _ _ (xrun_le x tr)) (hf a _)

private theorem xtotal_logEvent {E : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT E)] (ev : E) :
    XTotal (ProtocolEvent.logEvent ev : Traceful Unit) := fun _ =>
  ⟨(), by
    simp only [DY.ProtocolEvent.logEvent_eq_1, DY.Traceful.run_bind,
      DY.appendEntry_eq_1, DY.Traceful.run_mk, DY.Traceful.run_pure]⟩

theorem xtotal_logEvent_tr (ev : TREvent) : XTotal (ProtocolEvent.logEvent ev : Traceful Unit) :=
  xtotal_logEvent ev

private theorem xtotal_traceLength : XTotal TripleRatchet.traceLength :=
  fun tr => ⟨tr.length, by simp only [TripleRatchet.traceLength, DY.Traceful.run_mk]⟩

private theorem xtotal_logSkippedKeys (s : TripleRatchet.SessionInfo) (pk : DY.Bytes) (r src : Nat) :
    ∀ (k : Nat) (ck : DY.Bytes) (n : UInt32), XTotal (TripleRatchet.logSkippedKeys s pk r src ck n k)
  | 0, _, _ => fun _ => ⟨(), by unfold TripleRatchet.logSkippedKeys; simp only [DY.Traceful.run_pure]⟩
  | k + 1, ck, n => by
    rw [TripleRatchet.logSkippedKeys]
    exact xtotal_bind (xtotal_logEvent _) fun _ => xtotal_logSkippedKeys s pk r src k _ _

/-! ## Success events -/

private def XEv {E : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT E)]
    (p : E → Bool) (n : Nat) (t : ExecTrace) : Prop :=
  ∃ i ev, n ≤ i ∧ t.getEventAt E i = some ev ∧ p ev = true

/-- A PQXDH event `p` accepts sits at an index `≥ n` of `t`. -/
def XEvPQ (p : PQXDHEvent → Bool) (n : Nat) (t : ExecTrace) : Prop := XEv p n t

theorem xgetEventAt_le_eq {E : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT E)]
    {t t' : ExecTrace} (hle : t ≤ t') {i : Nat} (hi : i < t.length) :
    t'.getEventAt E i = t.getEventAt E i := by
  simp only [DY.Trace.getEventAt_eq_1]
  rw [xat?_le_eq hle hi]

private theorem xgetEventAt_le {E : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT E)]
    {t t' : ExecTrace} (hle : t ≤ t') {i : Nat} {ev : E} (h : t.getEventAt E i = some ev) :
    t'.getEventAt E i = some ev := by
  simp only [DY.Trace.getEventAt_eq_1] at h ⊢
  rcases he : (t.at? i : Option (ProtocolEvent.ExecEntryT E)) with _ | e
  · rw [he] at h; cases h
  · rw [he] at h; rw [xat?_le_some hle he]; exact h

theorem xlt_of_getEventAt {E : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT E)]
    {t : ExecTrace} {i : Nat} {ev : E} (h : t.getEventAt E i = some ev) : i < t.length := by
  simp only [DY.Trace.getEventAt_eq_1] at h
  rcases he : (t.at? i : Option (ProtocolEvent.ExecEntryT E)) with _ | e
  · rw [he] at h; cases h
  · exact xlt_of_at?_some he

private theorem xev_anti {E : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT E)]
    {p : E → Bool} : QAnti (XEv p) :=
  fun _ _ _ hle ⟨i, ev, hi, he, hp⟩ => ⟨i, ev, Nat.le_trans hle hi, he, hp⟩

private theorem xev_mono {E : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT E)]
    {p : E → Bool} : QMono (XEv p) :=
  fun _ _ _ hle ⟨i, ev, hi, he, hp⟩ => ⟨i, ev, hi, xgetEventAt_le hle he, hp⟩

private theorem xest_logEvent {E : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT E)]
    {p : E → Bool} (ev : E) (hp : p ev = true) :
    XEst (XEv p) (ProtocolEvent.logEvent ev : Traceful Unit) := fun tr => by
  have h : ((((ProtocolEvent.logEvent ev : Traceful Unit).run tr).2.val).at? tr.length :
      Option (ProtocolEvent.ExecEntryT E)) = some ⟨ev⟩ := by
    simp only [DY.ProtocolEvent.logEvent_eq_1, DY.Traceful.run_bind, DY.appendEntry_eq_1,
      DY.Traceful.run_mk, DY.Traceful.run_pure]
    exact Trace.at?_append tr (⟨ev⟩ : ProtocolEvent.ExecEntryT E)
  exact ⟨tr.length, ev, Nat.le_refl _, by simp only [DY.Trace.getEventAt_eq_1, h], hp⟩

private def isReceivedEv : TREvent → Bool
  | .Received .. => true
  | _ => false

/-! ## Compromise and exposure absence via `CompStepWP` -/

private def XNL (n : Nat) (t : ExecTrace) : Prop :=
  (∀ i ev, n ≤ i → t.getEventAt PQXDHEvent i = some ev → xplPqLeakEv ev = false) ∧
    (∀ i ev, n ≤ i → t.getEventAt TREvent i = some ev → xplTrLeakEv ev = false)

private theorem xnl_append_part {n : Nat} {E Ev : Type} [ExecTraceTypes.Has E]
    [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)] {t : ExecTrace} (e : E) {p : Ev → Bool}
    (ht : ∀ i ev, n ≤ i → t.getEventAt Ev i = some ev → p ev = false)
    (hl : ∀ ev, ((t.append e).at? t.length : Option (ProtocolEvent.ExecEntryT Ev)) = some ev →
      p ev.ev = false) :
    ∀ i ev, n ≤ i → (t.append e).getEventAt Ev i = some ev → p ev = false := fun i ev hi he => by
  have hlen : (t.append e).length = t.length + 1 := by
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  by_cases hlt : i < t.length
  · rw [xgetEventAt_le_eq (Trace.append_le t e) hlt] at he
    exact ht i ev hi he
  · obtain rfl : i = t.length := by have := xlt_of_getEventAt he; omega
    simp only [DY.Trace.getEventAt_eq_1] at he
    rcases hx : ((t.append e).at? t.length : Option (ProtocolEvent.ExecEntryT Ev)) with _ | x
    · rw [hx] at he; cases he
    · rw [hx] at he; cases he; exact hl x hx

private theorem xnl_append_none {E Ev : Type} [ExecTraceTypes.Has E]
    [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)] {t : ExecTrace} (e : E)
    (hp : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (ProtocolEvent.ExecEntryT Ev)) = none) {ev : ProtocolEvent.ExecEntryT Ev}
    (hx : ((t.append e).at? t.length : Option (ProtocolEvent.ExecEntryT Ev)) = some ev) : False := by
  have hlt : t.length < (t.append e).length := by
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
  simp only [DY.Trace.at?, hlt, ↓reduceDIte, xtrace_append_at_length, hp] at hx
  cases hx

private theorem xnl_append_other {n : Nat} {E : Type} [ExecTraceTypes.Has E] {t : ExecTrace} (e : E)
    (h1 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (ProtocolEvent.ExecEntryT PQXDHEvent)) = none)
    (h2 : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (ProtocolEvent.ExecEntryT TREvent)) = none) (ht : XNL n t) : XNL n (t.append e) :=
  ⟨xnl_append_part e ht.1 fun _ hx => (xnl_append_none e h1 hx).elim,
    xnl_append_part e ht.2 fun _ hx => (xnl_append_none e h2 hx).elim⟩

private theorem xnl_append_pq {n : Nat} {t : ExecTrace} {ev : PQXDHEvent}
    (hl : xplPqLeakEv ev = false) (ht : XNL n t) : XNL n (t.append (PQEvE ev)) :=
  ⟨xnl_append_part _ ht.1 fun _ hx => by rw [Trace.at?_append] at hx; cases hx; exact hl,
    xnl_append_part _ ht.2 fun _ hx => (xnl_append_none _ rfl hx).elim⟩

private theorem xnl_append_tr {n : Nat} {t : ExecTrace} {ev : TREvent}
    (hl : xplTrLeakEv ev = false) (ht : XNL n t) : XNL n (t.append (TREvE ev)) :=
  ⟨xnl_append_part _ ht.1 fun _ hx => (xnl_append_none _ rfl hx).elim,
    xnl_append_part _ ht.2 fun _ hx => by rw [Trace.at?_append] at hx; cases hx; exact hl⟩

local macro "xnl_step" : tactic =>
  `(tactic| first
    | with_reducible refine Preserves.bind ?_ fun _ => ?_
    | with_reducible exact preserves_sendMessage (fun _ _ => xnl_append_other _ rfl rfl) _
    | with_reducible exact preserves_genRand (fun _ _ => xnl_append_other _ rfl rfl) _
    | with_reducible exact preserves_storeLocalState_tr (fun _ => xnl_append_other _ rfl rfl)
    | with_reducible exact preserves_logEvent_pq (fun _ => xnl_append_pq rfl)
    | with_reducible exact preserves_logEvent_tr (fun _ => xnl_append_tr rfl)
    | with_reducible exact preserves_logEvent_c (fun _ => xnl_append_other _ rfl rfl)
    | with_reducible exact preserves_logSkippedKeys_sk (fun _ _ _ _ _ _ _ => xnl_append_tr rfl) _ _ _ _ _ _ _
    | with_reducible exact preserves_ensureReceiverChain (fun _ _ => xnl_append_other _ rfl rfl) _ _
    | with_reducible exact Preserves.getLocalState_tr _ _
    | with_reducible exact Preserves.receiveSignalMsg _
    | with_reducible exact Preserves.receiveMessage _
    | with_reducible exact Preserves.verifyMacAndDecrypt _ _ _ _
    | with_reducible exact Preserves.guardP _
    | with_reducible exact Preserves.guardTrace _
    | with_reducible exact Preserves.traceLength
    | with_reducible exact Preserves.getEntry _
    | with_reducible exact Preserves.pure _
    | with_reducible exact Preserves.failure
    | unfold TripleRatchet.logMessageKeyAndStore
    | split)

private theorem xnl_move {m : Move} {tr : ExecTrace} (hs : m.isSetup = false) (hk : ¬ LeakKind m) :
    XNL tr.length (m.next tr) := by
  let Inv := XNL tr.length
  have h0 : Inv tr := ⟨fun i _ hi he => absurd (xlt_of_getEventAt he) (by omega),
    fun i _ hi he => absurd (xlt_of_getEventAt he) (by omega)⟩
  have hEnc : ∀ me si cl pq, Preserves Inv (TripleRatchet.messageEncrypt me si cl pq) := fun me si cl pq => by
    unfold TripleRatchet.messageEncrypt
    repeat' xnl_step
  have bp : ∀ {α} {x : Traceful α}, Preserves Inv x →
      Inv ((x >>= fun _ => (pure () : Traceful Unit)).run tr).2.val :=
    fun h => (Preserves.bind h fun _ => Preserves.pure _) tr h0
  cases m with
  | setup => cases hs
  | aliceStart a b i r h _ =>
    exact bp (preserves_aliceStart_honest (fun _ _ => xnl_append_other _ rfl rfl)
      (fun _ _ => xnl_append_other _ rfl rfl) (fun _ _ _ _ _ _ _ _ _ _ _ => xnl_append_pq rfl)
      (fun _ _ _ _ _ => xnl_append_tr rfl) (fun _ _ => xnl_append_other _ rfl rfl)
      (fun _ _ _ => xnl_append_other _ rfl rfl) a b i r h)
  | bobStart b a kh r mh pq sp _ =>
    unfold Move.next Move.act
    rw [xrun_bind_unit]
    sym_zeta_simp [DY.Libsignal.Composed.bobStart_eq_inline]
    refine bind_bobHandshake_at b a kh r mh.ek mh.ct tr h0 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
    exact (show Preserves Inv _ by repeat' xnl_step) tr h0
  | encrypt me si cl pq _ => exact bp (hEnc me si cl pq)
  | encryptAbort me si => exact bp (preserves_messageEncryptAbort (fun _ _ => xnl_append_other _ rfl rfl) me si)
  | encryptFail me si cl =>
    unfold Move.next Move.act
    rw [DY.Traceful.run_bind]
    unfold TripleRatchet.traceLength
    rw [DY.Traceful.run_mk]
    exact bp (hEnc me si cl (tr.length + 3))
  | decrypt me si mi pq sp _ =>
    unfold Move.next Move.act
    rw [xrun_bind_unit]
    sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
    exact (show Preserves Inv _ by repeat' xnl_step) tr h0
  | decryptSkipped me si mi k pq sp _ =>
    unfold Move.next Move.act
    rw [xrun_bind_unit]
    unfold TripleRatchet.messageDecryptSkipped
    exact (show Preserves Inv _ by repeat' xnl_step) tr h0
  | reject _ =>
    unfold Move.next Move.act
    rw [DY.Traceful.run_pure]
    exact h0
  | attackerSend t => exact bp (preserves_sendMessage (fun _ _ => xnl_append_other _ rfl rfl) t)
  | brkDH => exact preserves_breakDH (fun _ => xnl_append_pq rfl) tr h0
  | brkKEM => exact preserves_breakKEM (fun _ => xnl_append_pq rfl) tr h0
  | _ => exact absurd trivial hk

private theorem exposures_nil_of_not_leakKind' {m : Move} {tr : ExecTrace} (hs : m.isSetup = false)
    (hk : ¬ LeakKind m) : exposures tr (m.next tr) = [] := by
  have hn := xnl_move (tr := tr) hs hk
  have hge : ∀ i ∈ newIndices tr (m.next tr), tr.length ≤ i := fun i hi => by
    simp only [newIndices, List.mem_range'] at hi
    obtain ⟨_, _, rfl⟩ := hi
    omega
  unfold exposures
  rw [List.append_eq_nil_iff, List.filterMap_eq_nil_iff, List.filterMap_eq_nil_iff]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · unfold pqExposureAt
    rcases he : (m.next tr).getEventAt PQXDHEvent i with _ | ev
    · rfl
    · have := hn.1 i ev (hge i hi) he
      cases ev <;> first | rfl | simp [xplPqLeakEv] at this
  · unfold trExposureAt
    rcases he : (m.next tr).getEventAt TREvent i with _ | ev
    · rfl
    · have := hn.2 i ev (hge i hi) he
      cases ev <;> first | rfl | simp [xplTrLeakEv] at this

/-! ## Receives and starts: quiet or success -/

local macro "xmix_step" : tactic =>
  `(tactic| first
    | exact fun tr => Or.inl (xquiet_of_fix xfix_failure tr)
    | with_reducible refine xmix_bind_quiet xev_anti (xquiet_of_fix (xfix_getLocalState _ _)) fun _ => ?_
    | with_reducible refine xmix_bind_quiet xev_anti (xquiet_of_fix (xfix_getEntry _)) fun _ => ?_
    | with_reducible refine xmix_bind_quiet xev_anti (xquiet_of_fix (xfix_guard _)) fun _ => ?_
    | with_reducible refine xmix_bind_quiet xev_anti (xquiet_of_fix (xfix_guardOnTrace _)) fun _ => ?_
    | with_reducible refine xmix_bind_quiet xev_anti (xquiet_of_fix (xfix_guardTrace _)) fun _ => ?_
    | with_reducible refine xmix_bind_quiet xev_anti (xquiet_of_fix (xfix_receiveMessage _)) fun _ => ?_
    | with_reducible refine xmix_bind_quiet xev_anti (xquiet_receiveSignalMsg _) fun _ => ?_
    | with_reducible refine xmix_bind_quiet xev_anti (xquiet_ensureReceiverChain _ _) fun _ => ?_
    | with_reducible refine xmix_bind_quiet xev_anti (xquiet_sendMessage _) fun _ => ?_
    | with_reducible refine xmix_bind_quiet xev_anti (xquiet_genRand _) fun _ => ?_
    | with_reducible refine xmix_bind_quiet xev_anti (xquiet_verifyMacAndDecrypt _ _ _ _) fun _ => ?_
    | with_reducible refine xmix_bind_quiet xev_anti (xquiet_bobHandshake _ _ _ _ _ _) fun _ => ?_
    | with_reducible refine xmix_bind_quiet xev_anti (xquiet_aliceHandshake _ _ _ _ _) fun _ => ?_
    | split)

local macro "xest_step" : tactic =>
  `(tactic| first
    | with_reducible exact xest_bind_left xev_mono (xest_logEvent _ rfl)
    | with_reducible refine xest_bind_total xev_anti (xtotal_logEvent _) fun _ => ?_
    | with_reducible refine xest_bind_total xev_anti xtotal_traceLength fun _ => ?_
    | with_reducible refine xest_bind_total xev_anti (xtotal_logSkippedKeys _ _ _ _ _ _ _) fun _ => ?_
    | split)

private theorem xmix_messageDecrypt (me : Participant) (stateIdx msgIdx pqIdx : Nat) (sp : UInt32) :
    XMix (XEv isReceivedEv) (TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx sp) := by
  sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
  repeat' xmix_step
  all_goals exact xmix_of_est (by repeat' xest_step)

private theorem xmix_messageDecryptSkipped (me : Participant) (si mi k pq : Nat) (sp : UInt32) :
    XMix (XEv isReceivedEv) (TripleRatchet.messageDecryptSkipped me si mi k pq sp) := by
  unfold TripleRatchet.messageDecryptSkipped
  repeat' xmix_step
  all_goals exact xmix_of_est (by repeat' xest_step)

private theorem xmix_bobStart (b a : Participant) (kh : PQXDH.BobKeyHandles) (r : Nat)
    (mh : PQXDH.PreKeyMsgHandles) (pq : Nat) (sp : UInt32) :
    XMix (XEvPQ isBobDone) (Composed.bobStart b a kh r mh pq sp) := by
  sym_zeta_simp [DY.Libsignal.Composed.bobStart_eq_inline]
  unfold XEvPQ
  repeat' xmix_step
  all_goals exact xmix_of_est (by repeat' xest_step)

theorem xmix_move_aliceStart (tr : ExecTrace) {a b : Participant} {i r : Nat}
    {h : PQXDH.BundleHandles} {shown : Nat} :
    XQuietFrom tr.length ((Move.aliceStart a b i r h shown).next tr) ∨
      XEvPQ isAliceDone tr.length ((Move.aliceStart a b i r h shown).next tr) :=
  xmix_bind_fix (by
    sym_zeta_simp [DY.Libsignal.Composed.aliceStart_eq_inline]
    unfold XEvPQ
    repeat' xmix_step
    exact xmix_of_est (by repeat' xest_step))
    (fun _ => xfix_pure _) tr

/-! ## Move-level `NoSessionEffect` and anchor lemmas -/

theorem xpl_noEff_of_quietFrom {m : Move} {tr : ExecTrace} (h : XQuietFrom tr.length (m.next tr)) :
    NoSessionEffect tr m := fun i hi => by
  simp only [newIndices, List.mem_range'] at hi
  obtain ⟨_, _, rfl⟩ := hi
  obtain ⟨h1, h2, h3, h4⟩ := h _ (Nat.le_add_right _ _)
  exact ⟨h1, Symbolic.Proofs.Swarm.CREF.Cli.MoveBrkLemmas.nonSessionPQAt_of_eq_none h2, h3, h4⟩

theorem xpl_mem_newIndices {tr t : ExecTrace} {i : Nat} (h1 : tr.length ≤ i) (h2 : i < t.length) :
    i ∈ newIndices tr t := by
  simp only [newIndices, List.mem_range']
  exact ⟨i - tr.length, by omega, by omega⟩

private theorem xpl_receivedPlaintext_ne_none {tr t : ExecTrace} (h : XEv isReceivedEv tr.length t) :
    receivedPlaintext tr t ≠ none := fun hnone => by
  obtain ⟨i, ev, hi, he, hp⟩ := h
  unfold receivedPlaintext at hnone
  have h0 := (List.findSome?_eq_none_iff.mp hnone) i (xpl_mem_newIndices hi (xlt_of_getEventAt he))
  rw [he] at h0
  cases ev <;> first | (simp at h0; done) | cases hp

theorem xpl_eventIdx_ne_none {p : PQXDHEvent → Bool} {tr t : ExecTrace} (h : XEvPQ p tr.length t) :
    eventIdx p tr t ≠ none := fun hnone => by
  obtain ⟨i, ev, hi, he, hp⟩ := h
  unfold eventIdx at hnone
  have h0 := (List.find?_eq_none.mp hnone) i (xpl_mem_newIndices hi (xlt_of_getEventAt he))
  rw [he] at h0
  simp [hp] at h0

theorem xpl_aliceVis_take_anchor {tr t : ExecTrace} {h : PQXDH.BundleHandles}
    {n : Nat} {v : VisEntry} (hv : v ∈ (aliceVis tr t h).take n) (ha : v.anchor ≠ none) :
    35 ≤ ((aliceVis tr t h).take n).length := by
  unfold aliceVis at hv ⊢
  generalize eventIdx isAliceDone tr t = d at hv ⊢
  generalize (newRandoms tr t).map (·.1) = rs at hv ⊢
  generalize hr0 : (⟨.recv, received tr ([h.spk, h.spkSig, h.pqpk, h.pqpkSig] ++ h.opk.toList),
    .bundle, none⟩ : VisEntry) = r0 at hv ⊢
  have hr0a : r0.anchor = none := by rw [← hr0]
  rcases rs with _ | ⟨ek, _ | ⟨e, rest⟩⟩
  · have := List.mem_of_mem_take hv
    simp only [aliceDraws, List.mem_singleton] at this
    subst this
    exact (ha hr0a).elim
  · have := List.mem_of_mem_take hv
    simp only [aliceDraws, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl <;> exact (ha (by first | exact hr0a | rfl)).elim
  · let X := r0 :: rngEntry ek :: kyberCoinEntries e
    have hX : ∀ w ∈ X, w.anchor = none := fun w hw => by
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hr0a
      · rcases List.mem_cons.1 hw with rfl | hw
        · rfl
        · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hw; rfl
    rw [show (r0 :: aliceDraws d (ek :: e :: rest)) =
      X ++ (rest.take 1).map (fun dhsA => ({ rngEntry dhsA with anchor := d } : VisEntry)) from rfl,
      List.take_append] at hv ⊢
    rcases List.mem_append.1 hv with hv | hv
    · exact (ha (hX v (List.mem_of_mem_take hv))).elim
    · have hpos := List.length_pos_of_mem hv
      have hlen : X.length = 34 := by simp [X, kyberCoinEntries]
      simp only [List.length_append, List.length_take] at hpos ⊢
      omega

end XplSteps

/-! ## Public transition lemmas -/

/-- A non-setup move emitting no visible entries has `NoSessionEffect`. -/
theorem noSessionEffect_of_vis_nil {m : Move} {tr : ExecTrace} (hs : m.isSetup = false)
    (ha : m.LogsSessionCompletion tr) (hv : m.vis tr = []) : NoSessionEffect tr m :=
  XplSteps.noSessionEffect_of_vis_nil' hs ha hv

/-- An `aliceStart` move emitting fewer than 35 visible entries has `NoSessionEffect`, since
`AliceDone` is anchored at the 35th entry (`dhsA`) of `aliceVis`. -/
theorem noSessionEffect_aliceStart_short {a b : Participant} {idStateIdx regIdxB : Nat}
    {h : PQXDH.BundleHandles} {shown : Nat} {tr : ExecTrace}
    (ha : (Move.aliceStart a b idStateIdx regIdxB h shown).LogsSessionCompletion tr)
    (hlen : ((Move.aliceStart a b idStateIdx regIdxB h shown).vis tr).length < 35) :
    NoSessionEffect tr (.aliceStart a b idStateIdx regIdxB h shown) := by
  rcases XplSteps.xmix_move_aliceStart tr (a := a) (b := b) (i := idStateIdx) (r := regIdxB) (h := h)
    (shown := shown) with hq | hq
  · exact XplSteps.xpl_noEff_of_quietFrom hq
  · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (XplSteps.xpl_eventIdx_ne_none hq)
    obtain ⟨v, hv, hva⟩ := ha.2 j hj
    have hex := XplSteps.exposures_nil_of_not_leakKind' (tr := tr) (m := .aliceStart a b idStateIdx regIdxB h shown)
      rfl (fun h => nomatch h)
    rw [xpl_vis_eq, hex, List.append_nil] at hv hlen
    dsimp only [xpl_ownVis] at hv hlen
    have := XplSteps.xpl_aliceVis_take_anchor hv (by rw [hva]; simp)
    omega

private theorem noEff_dec_of_no_accept {m : Move} {tr : ExecTrace} {si mi : Nat} {w : Bool}
    (hown : xpl_ownVis m tr = decVis tr (m.next tr) si mi w)
    (hmix : XplSteps.XQuietFrom tr.length (m.next tr) ∨ XplSteps.XEv XplSteps.isReceivedEv tr.length (m.next tr))
    (hacc : ∀ v ∈ m.vis tr, v.kind ≠ .accept) : NoSessionEffect tr m := by
  rcases hmix with h | h
  · exact XplSteps.xpl_noEff_of_quietFrom h
  · obtain ⟨pt, hpt⟩ := Option.ne_none_iff_exists'.1 (XplSteps.xpl_receivedPlaintext_ne_none h)
    refine absurd rfl (hacc ⟨.accept, [pt], .single, none⟩ ?_)
    rw [xpl_vis_eq]
    refine List.mem_append_left _ ?_
    rw [hown]
    unfold decVis
    rw [hpt]
    simp

/-- An `RpkKind` move whose visible entries contain no `.accept` entry has `NoSessionEffect`. -/
theorem noSessionEffect_of_no_accept {m : Move} {tr : ExecTrace} (hk : RpkKind m)
    (ha : m.LogsSessionCompletion tr) (hacc : ∀ v ∈ m.vis tr, v.kind ≠ .accept) : NoSessionEffect tr m := by
  cases m
  case decrypt me si mi pq sp w =>
    exact noEff_dec_of_no_accept rfl
      (XplSteps.xmix_bind_fix (XplSteps.xmix_messageDecrypt me si mi pq sp) (fun _ => XplSteps.xfix_pure _) tr)
      hacc
  case decryptSkipped me si mi k pq sp w =>
    exact noEff_dec_of_no_accept rfl
      (XplSteps.xmix_bind_fix (XplSteps.xmix_messageDecryptSkipped me si mi k pq sp)
        (fun _ => XplSteps.xfix_pure _) tr)
      hacc
  case bobStart b a kh r mh pq sp shown =>
    rcases XplSteps.xmix_bind_fix (XplSteps.xmix_bobStart b a kh r mh pq sp) (fun _ => XplSteps.xfix_pure _) tr
      with h | h
    · exact XplSteps.xpl_noEff_of_quietFrom h
    · obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (XplSteps.xpl_eventIdx_ne_none h)
      obtain ⟨v, hv, hva⟩ := ha.2 j hj
      have hv' := hv
      have hex := XplSteps.exposures_nil_of_not_leakKind' (tr := tr)
        (m := .bobStart b a kh r mh pq sp shown) rfl (fun h => nomatch h)
      rw [xpl_vis_eq, hex, List.append_nil] at hv'
      have hvb : v ∈ bobVis tr ((Move.bobStart b a kh r mh pq sp shown).next tr) mh (bobOpkPk b kh tr) :=
        List.mem_of_mem_take hv'
      have hk_acc : v.kind = .accept := by
        unfold bobVis at hvb
        rcases List.mem_cons.1 hvb with rfl | hvb
        · simp at hva
        · rcases List.mem_append.1 hvb with hvb | hvb
          · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hvb; simp [rngEntry] at hva
          · rcases hp : receivedPlaintext tr ((Move.bobStart b a kh r mh pq sp shown).next tr) with _ | m
            · rw [hp] at hvb; simp at hvb
            · rw [hp] at hvb
              simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hvb
              subst hvb
              rfl
      exact absurd hk_acc (hacc v hv)
  case reject draws =>
    exact XplSteps.xpl_noEff_of_next_eq (by unfold Move.next Move.act; simp only [DY.Traceful.run_pure])
  all_goals cases hk

/-- A non-setup move outside `LeakKind` emits no exposure entries. -/
theorem exposures_nil_of_not_leakKind {m : Move} {tr : ExecTrace} (hs : m.isSetup = false)
    (hk : ¬ LeakKind m) : exposures tr (m.next tr) = [] :=
  XplSteps.exposures_nil_of_not_leakKind' hs hk

/-- The head visible entry of a non-setup move has kind `.recv`, `.pt`, or `.leak`. -/
theorem xpl_vis_head_kind {m : Move} {tr : ExecTrace} (hs : m.isSetup = false) (ha : m.LogsSessionCompletion tr) :
    ∀ v ∈ (m.vis tr).head?, v.kind = .recv ∨ v.kind = .pt ∨ v.kind = .leak :=
  XplSteps.xpl_vis_head_kind' hs ha

end Symbolic.Swarm.CREF
