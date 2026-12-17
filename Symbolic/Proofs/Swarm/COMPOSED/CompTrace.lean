/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Model.Instance
public import Symbolic.Proofs.SpecLemmas.ModelProofDefs
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.Random
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import Symbolic.Proofs.DyWP.ComposedWP

/-!
# Composed Trace Entries, Monad Lemmas, and Reachability Induction

Defines entry abbreviations, prefix monotonicity and append lemmas, `BaseAttackerKnows`
simplifications, `Traceful` preservation combinators, handshake unpackers, and the 23-branch
reachability induction principle for `DY.Libsignal.Composed`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.COMPOSED.CompTrace

open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.PQKem DY.Signature DY.X25519
open DY.Libsignal.TripleRatchet (x25519LowOrder TRState TREvent TRSignalMsg SessionInfo KeyDir
  receiveSignalMsg verifyMacAndDecrypt logMessageKeyAndStore traceLength guardTrace
  messageEncrypt messageEncryptAbort messageDecrypt messageDecryptSkipped
  exposeKey exposeSpqr exposeSkipped)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent KeyKind HandshakeKeys BundleHandles BobKeyHandles
  AliceHandshakeOut BobHandshakeOut encodeEC encodeKEM isCanonicalKey guardTrace getKey
  lookupIdentity aliceAgreement bobAgreement aliceHandshake bobHandshake registerIdentity
  registerCorruptIdentity genSignedPrekey genPQPrekey genOneTimePrekey compromiseIK compromiseSPK
  compromisePQSPK compromiseOPK breakDH breakKEM invertDH invertKEM)
open DY.Libsignal.Composed
open DY.PersistentGlobalState (getGlobalState_eq_1)
open DY.PersistentLocalState (getLocalState_eq_1)
open DY.SubBaseAttackerKnowledge (combine_attackerKnows)
open Symbolic.Proofs.DyWP

/-! ## Entry Abbreviations and Random Terms -/

abbrev NetEntry : Type := Network.ExecEntryT
abbrev RndEntry : Type := Random.ExecEntryT
abbrev TREntry : Type := ProtocolEvent.ExecEntryT TREvent
abbrev PQXDHEntry : Type := ProtocolEvent.ExecEntryT PQXDHEvent
abbrev CEntry : Type := ProtocolEvent.ExecEntryT ComposedEvent
abbrev TRStEntry : Type := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)
abbrev PQXDHStEntry : Type := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState PQXDHState)

abbrev NetE (msg : Bytes) : NetEntry := ⟨msg⟩
abbrev RndE (n : Nat) : RndEntry := ⟨n⟩
abbrev TREvE (ev : TREvent) : TREntry := ⟨ev⟩
abbrev PQEvE (ev : PQXDHEvent) : PQXDHEntry := ⟨ev⟩
abbrev CEvE (ev : ComposedEvent) : CEntry := ⟨ev⟩
abbrev TRStE (me : Participant) (st : TRState) : TRStEntry :=
  ⟨({ participant := me, state := st } : PersistentLocalState.LocalState TRState)⟩
abbrev PQStE (me : Participant) (st : PQXDHState) : PQXDHStEntry :=
  ⟨({ participant := me, state := st } : PersistentLocalState.LocalState PQXDHState)⟩

/-- Symbolic random term generated at trace index `t` with byte length `size`. -/
abbrev mkRand (t size : Nat) : Bytes := BytesView.pack (SubF := Random.Random) { timestamp := t, size := size }

theorem mkRand_inj {t₁ s₁ t₂ s₂ : Nat} (h : mkRand t₁ s₁ = mkRand t₂ s₂) : t₁ = t₂ ∧ s₁ = s₂ := by
  have hv := congrArg (fun x : Bytes => x.view? Random.Random) h
  simpa only [mkRand, BytesView.view_pack, Option.some.injEq, Random.Random.mk.injEq] using hv

/-! ## Trace Indexing, Monotonicity, and Cross-Entry Disjointness -/

theorem proj_inj_eq {E : Type} [ExecTraceTypes.Has E] (e : E) :
    (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = some e :=
  ComposedWP.proj_inj_eq e

theorem at?_le_some {E : Type} [ExecTraceTypes.Has E] {tr tr' : ExecTrace} (hle : tr ≤ tr')
    {i : Nat} {x : E} (h : (tr.at? i : Option E) = some x) : (tr'.at? i : Option E) = some x :=
  ComposedWP.at?_mono hle h

theorem at?_append_of_lt {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) {i : Nat} (hi : i < tr.length) :
    ((tr.append e).at? i : Option E2) = (tr.at? i : Option E2) :=
  ComposedWP.at?_append_of_lt tr e hi

theorem at?_append_here {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    ((tr.append e).at? tr.length : Option E) = some e :=
  Trace.at?_append tr e

theorem at?_append_cases {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    {tr : ExecTrace} {e : E1} {x : E2} {i : Nat} (h : ((tr.append e).at? i : Option E2) = some x) :
    (i < tr.length ∧ (tr.at? i : Option E2) = some x) ∨
    (i = tr.length ∧ (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E2) = some x) :=
  ComposedWP.at?_append_cases h

theorem at?_disjoint {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    {tr : ExecTrace} {i : Nat} {x₁ : E1} {x₂ : E2}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj x₁ : ExecTrace.Entry) : Option E2) = none)
    (h₁ : (tr.at? i : Option E1) = some x₁) (h₂ : (tr.at? i : Option E2) = some x₂) : False := by
  rw [Trace.at?_eq_some] at h₁ h₂
  have hp := congrArg (TraceEntryHas.proj : ExecTrace.Entry → Option E2) (h₁.2.symm.trans h₂.2)
  rw [hnone, proj_inj_eq] at hp; cases hp

/-! ## Events, Stored States, Randomness, Network, and Base Attacker Knowledge -/

theorem eventLoggedAt_mono {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr tr' : ExecTrace} (hle : tr ≤ tr') {ev : Ev} {i : Nat} (h : tr.EventLoggedAt ev i) :
    tr'.EventLoggedAt ev i := ComposedWP.eventLoggedAt_mono hle h

theorem eventLogged_mono {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr tr' : ExecTrace} (hle : tr ≤ tr') {ev : Ev} (h : tr.EventLogged ev) : tr'.EventLogged ev :=
  let ⟨i, hi⟩ := h; ⟨i, eventLoggedAt_mono hle hi⟩

theorem eventLoggedAt_here {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)] (tr : ExecTrace) (ev : Ev) :
    (tr.append (⟨ev⟩ : ProtocolEvent.ExecEntryT Ev)).EventLoggedAt ev tr.length :=
  (DY.Trace.EventLoggedAt_eq_1 _ _ _).mpr (Trace.at?_append tr _)

theorem eventLogged_here {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)] (tr : ExecTrace) (ev : Ev) :
    (tr.append (⟨ev⟩ : ProtocolEvent.ExecEntryT Ev)).EventLogged ev :=
  ⟨tr.length, eventLoggedAt_here tr ev⟩

theorem eventLoggedAt_append_same {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {ev₀ ev : Ev} {i : Nat}
    (h : (tr.append (⟨ev₀⟩ : ProtocolEvent.ExecEntryT Ev)).EventLoggedAt ev i) :
    (i < tr.length ∧ tr.EventLoggedAt ev i) ∨ (i = tr.length ∧ ev₀ = ev) :=
  ComposedWP.eventLoggedAt_append_same h

theorem eventLoggedAt_append_other {E Ev : Type}
    [ExecTraceTypes.Has E] [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {e : E} (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (ProtocolEvent.ExecEntryT Ev)) = none)
    {ev : Ev} {i : Nat} (h : (tr.append e).EventLoggedAt ev i) : tr.EventLoggedAt ev i :=
  ComposedWP.eventLoggedAt_append_other hnone h

theorem eventLogged_append_same_iff {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {ev₀ ev : Ev} :
    (tr.append (⟨ev₀⟩ : ProtocolEvent.ExecEntryT Ev)).EventLogged ev ↔ tr.EventLogged ev ∨ ev₀ = ev :=
  ⟨fun ⟨i, hi⟩ => (eventLoggedAt_append_same hi).imp (fun ⟨_, h⟩ => ⟨i, h⟩) (fun ⟨_, h⟩ => h),
   fun h => h.elim (eventLogged_mono (Trace.append_le tr _)) (fun hEq => hEq ▸ eventLogged_here tr ev₀)⟩

theorem eventLogged_append_other_iff {E Ev : Type}
    [ExecTraceTypes.Has E] [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {e : E} (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (ProtocolEvent.ExecEntryT Ev)) = none)
    {ev : Ev} : (tr.append e).EventLogged ev ↔ tr.EventLogged ev :=
  ⟨fun ⟨i, hi⟩ => ⟨i, eventLoggedAt_append_other hnone hi⟩, eventLogged_mono (Trace.append_le tr e)⟩

/-- `TRState` snapshot `st` stored for participant `p` at trace index `i`. -/
abbrev TRStateStoredAt (p : Participant) (st : TRState) (i : Nat) (tr : ExecTrace) : Prop :=
  (tr.at? i : Option TRStEntry) = some (TRStE p st)

/-- `PQXDHState` entry `st` stored for participant `p` at trace index `i`. -/
@[expose] def PQXDHStoredAt (tr : ExecTrace) (p : Participant) (st : PQXDHState) (i : Nat) : Prop :=
  (tr.at? i : Option PQXDHStEntry) = some (PQStE p st)

theorem trStateStoredAt_mono {tr tr' : ExecTrace} (hle : tr ≤ tr')
    {p : Participant} {st : TRState} {i : Nat} (h : TRStateStoredAt p st i tr) : TRStateStoredAt p st i tr' :=
  at?_le_some hle h

theorem pqxdhStoredAt_mono {tr tr' : ExecTrace} (hle : tr ≤ tr')
    {p : Participant} {st : PQXDHState} {i : Nat} (h : PQXDHStoredAt tr p st i) : PQXDHStoredAt tr' p st i :=
  at?_le_some hle h

theorem trStateStoredAt_here (tr : ExecTrace) (p : Participant) (st : TRState) :
    TRStateStoredAt p st tr.length (tr.append (TRStE p st)) := Trace.at?_append tr (TRStE p st)

theorem trStateStoredAt_append_same {tr : ExecTrace} {p₀ p : Participant}
    {st₀ st : TRState} {j : Nat} (h : TRStateStoredAt p st j (tr.append (TRStE p₀ st₀))) :
    (j < tr.length ∧ TRStateStoredAt p st j tr) ∨ (j = tr.length ∧ p₀ = p ∧ st₀ = st) :=
  ComposedWP.trStateStoredAt_append_same h

theorem trStateStoredAt_append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none)
    {p : Participant} {st : TRState} {j : Nat} (h : TRStateStoredAt p st j (tr.append e)) :
    TRStateStoredAt p st j tr := ComposedWP.trStateStoredAt_append_other hnone h

theorem pqxdhStoredAt_append_same {tr : ExecTrace} {p₀ p : Participant}
    {st₀ st : PQXDHState} {j : Nat} (h : PQXDHStoredAt (tr.append (PQStE p₀ st₀)) p st j) :
    (j < tr.length ∧ PQXDHStoredAt tr p st j) ∨ (j = tr.length ∧ p₀ = p ∧ st₀ = st) := by
  rcases at?_append_cases h with ⟨hj, h⟩ | ⟨rfl, hp⟩
  · exact .inl ⟨hj, h⟩
  · rw [proj_inj_eq] at hp; injection hp with hp; injection hp with hp; injection hp with hp1 hp2
    exact .inr ⟨rfl, hp1, hp2⟩

theorem pqxdhStoredAt_append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHStEntry) = none)
    {p : Participant} {st : PQXDHState} {j : Nat} (h : PQXDHStoredAt (tr.append e) p st j) :
    PQXDHStoredAt tr p st j :=
  (at?_append_cases h).elim And.right fun ⟨_, hp⟩ => by rw [hnone] at hp; cases hp

/-- Random draw of `n` bytes recorded at trace index `i`. -/
@[expose] def RandAt (tr : ExecTrace) (i n : Nat) : Prop := (tr.at? i : Option RndEntry) = some (RndE n)

theorem randAt_mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {i n : Nat} (h : RandAt tr i n) : RandAt tr' i n :=
  at?_le_some hle h

theorem randAt_here (tr : ExecTrace) (n : Nat) : RandAt (tr.append (RndE n)) tr.length n :=
  Trace.at?_append tr (RndE n)

/-- Network message `msg` recorded at trace index `idx`. -/
@[expose] def NetMsgAt (msg : Bytes) (idx : Nat) (tr : ExecTrace) : Prop :=
  (tr.at? idx : Option NetEntry) = some (NetE msg)

theorem NetMsgAt.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {msg : Bytes} {idx : Nat}
    (h : NetMsgAt msg idx tr) : NetMsgAt msg idx tr' := at?_le_some hle h

theorem NetMsgAt.baseAttackerKnows {msg : Bytes} {idx : Nat} {tr : ExecTrace}
    (h : NetMsgAt msg idx tr) : Trace.BaseAttackerKnows tr msg := by
  unfold NetMsgAt at h; rw [Trace.at?_eq_some] at h; obtain ⟨hi, hat⟩ := h
  induction tr with
  | nil => simp [DY.Trace.length_eq_1] at hi
  | snoc tr' entry ih =>
    rw [DY.Trace.at_eq_2] at hat; rw [DY.Trace.BaseAttackerKnows_eq_2]; split at hat
    · subst hat
      have h0 : BaseAttackerKnowledge.attackerKnows.attackerKnows tr' (TraceEntryHas.inj (NetE msg)) msg = (msg = msg) :=
        (combine_attackerKnows DY.Libsignal.Composed.baseAttackerKnowledge.internal tr' _ msg).trans
          (DY.Network.baseAttackerKnowledge_attackerKnows tr' (NetE msg) msg)
      exact .inl (h0.mpr rfl)
    · exact .inr (ih (DY.Trace.at_snoc_lt_aux hi ‹_›) hat)

theorem NetMsgAt.attackerKnows {msg : Bytes} {idx : Nat} {tr : ExecTrace}
    (h : NetMsgAt msg idx tr) : msg.AttackerKnows tr :=
  Bytes.AttackerKnows.prove_from_base msg tr h.baseAttackerKnows

@[simp] theorem baseAttackerKnows_append_net (tr : ExecTrace) (msg b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (NetE msg)) b ↔ b = msg ∨ Trace.BaseAttackerKnows tr b :=
  ComposedWP.baseAttackerKnows_append_net tr msg b

@[simp] theorem baseAttackerKnows_append_rnd (tr : ExecTrace) (n : Nat) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (RndE n)) b ↔ Trace.BaseAttackerKnows tr b :=
  ComposedWP.baseAttackerKnows_append_rnd tr n b

@[simp] theorem baseAttackerKnows_append_trEv (tr : ExecTrace) (ev : TREvent) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (TREvE ev)) b ↔ Trace.BaseAttackerKnows tr b :=
  ComposedWP.baseAttackerKnows_append_trEv tr ev b

@[simp] theorem baseAttackerKnows_append_pqEv (tr : ExecTrace) (ev : PQXDHEvent) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (PQEvE ev)) b ↔ Trace.BaseAttackerKnows tr b :=
  ComposedWP.baseAttackerKnows_append_pqEv tr ev b

@[simp] theorem baseAttackerKnows_append_cEv (tr : ExecTrace) (ev : ComposedEvent) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (CEvE ev)) b ↔ Trace.BaseAttackerKnows tr b :=
  ComposedWP.baseAttackerKnows_append_cEv tr ev b

@[simp] theorem baseAttackerKnows_append_trSt (tr : ExecTrace) (me : Participant) (st : TRState) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (TRStE me st)) b ↔ Trace.BaseAttackerKnows tr b := by
  let e : ExecTrace.Entry := TraceEntryHas.inj (TRStE me st)
  have h0 : BaseAttackerKnowledge.attackerKnows.attackerKnows tr e b = False :=
    (((combine_attackerKnows DY.Libsignal.Composed.baseAttackerKnowledge.internal tr e b).trans
      (combine_attackerKnows (PersistentLocalState.CompromisableState.baseAttackerKnowledge.internal TRState) tr e.entry b)).trans
      (combine_attackerKnows (PersistentLocalState.State.baseAttackerKnowledge.internal TRState) tr e.entry.entry b)).trans
      (DY.PersistentGlobalState.State.baseAttackerKnowledge_attackerKnows
        (PersistentLocalState.LocalState TRState) tr (TRStE me st) b)
  rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2, h0]; exact iff_of_eq (false_or _)

@[simp] theorem baseAttackerKnows_append_pqSt (tr : ExecTrace) (me : Participant) (st : PQXDHState) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (PQStE me st)) b ↔ Trace.BaseAttackerKnows tr b := by
  let e : ExecTrace.Entry := TraceEntryHas.inj (PQStE me st)
  have h0 : BaseAttackerKnowledge.attackerKnows.attackerKnows tr e b = False :=
    (((combine_attackerKnows DY.Libsignal.Composed.baseAttackerKnowledge.internal tr e b).trans
      (combine_attackerKnows (PersistentLocalState.CompromisableState.baseAttackerKnowledge.internal PQXDHState) tr e.entry b)).trans
      (combine_attackerKnows (PersistentLocalState.State.baseAttackerKnowledge.internal PQXDHState) tr e.entry.entry b)).trans
      (DY.PersistentGlobalState.State.baseAttackerKnowledge_attackerKnows
        (PersistentLocalState.LocalState PQXDHState) tr (PQStE me st) b)
  rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2, h0]; exact iff_of_eq (false_or _)

/-! ## Traceful Monad and Preservation Combinators -/

/-- A `Traceful` computation preserves trace predicate `Inv`. -/
@[expose] def Preserves (Inv : ExecTrace → Prop) {α : Type} (m : Traceful α) : Prop :=
  ∀ tr, Inv tr → Inv (m.run tr).2.val

theorem run_bind_fst {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).1 = match (x.run tr).1 with | some a => ((f a).run (x.run tr).2.val).1 | none => none :=
  ComposedWP.run_bind_fst x f tr

theorem run_bind_snd {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).2.val = match (x.run tr).1 with
      | some a => ((f a).run (x.run tr).2.val).2.val | none => (x.run tr).2.val :=
  ComposedWP.run_bind_snd x f tr

theorem run_bind_assoc_snd {α β γ : Type} (x : Traceful α) (f : α → Traceful β)
    (g : β → Traceful γ) (tr : ExecTrace) :
    (((x >>= f) >>= g).run tr).2.val = ((x >>= fun a => f a >>= g).run tr).2.val := by
  rw [run_bind_snd, run_bind_fst, run_bind_snd, run_bind_snd]
  rcases x.run tr with ⟨_ | a, tr1⟩
  · rfl
  · exact (run_bind_snd (f a) g tr1.val).symm

theorem run_pure_bind_snd {α β : Type} (a : α) (f : α → Traceful β) (tr : ExecTrace) :
    (((Pure.pure a : Traceful α) >>= f).run tr).2.val = ((f a).run tr).2.val := by
  rw [run_bind_snd, Traceful.run_pure]

theorem run_genRand_bind_snd {α : Type} (n : Nat) (f : Bytes → Traceful α) (tr : ExecTrace) :
    ((Random.genRand n >>= f).run tr).2.val = ((f (mkRand tr.length n)).run (tr.append (RndE n))).2.val := by
  simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1]
  rw [run_bind_assoc_snd, run_bind_snd, Traceful.run_mk]; dsimp only; rw [run_pure_bind_snd]

theorem Preserves.of_id {Inv : ExecTrace → Prop} {α : Type} {x : Traceful α}
    (hx : ∀ tr, (x.run tr).2.val = tr) : Preserves Inv x := ComposedWP.Preserves.of_id hx
theorem Preserves.pure {Inv : ExecTrace → Prop} {α : Type} (a : α) : Preserves Inv (Pure.pure a : Traceful α) :=
  ComposedWP.Preserves.pure a
theorem Preserves.failure {Inv : ExecTrace → Prop} {α : Type} : Preserves Inv (failure : Traceful α) :=
  ComposedWP.Preserves.failure
theorem Preserves.guardP {Inv : ExecTrace → Prop} (p : Prop) [Decidable p] :
    Preserves Inv (_root_.guard p : Traceful Unit) := ComposedWP.Preserves.guardP p
theorem Preserves.requireTracePredicate {Inv : ExecTrace → Prop} (p : ExecTrace → Bool) :
    Preserves Inv (DY.Libsignal.PQXDH.guardTrace p) := ComposedWP.Preserves.requireTracePredicate p
theorem Preserves.guardTrace {Inv : ExecTrace → Prop} (p : ExecTrace → Bool) : Preserves Inv (guardTrace p) :=
  ComposedWP.Preserves.guardTrace p
theorem Preserves.monadLiftErr {Inv : ExecTrace → Prop} {α : Type} (x : Err α) :
    Preserves Inv (monadLift x : Traceful α) := ComposedWP.Preserves.monadLiftErr x
theorem Preserves.traceLength {Inv : ExecTrace → Prop} : Preserves Inv traceLength :=
  ComposedWP.Preserves.traceLength
theorem Preserves.getEntry {Inv : ExecTrace → Prop} {E : Type} [ExecTraceTypes.Has E] (h : Nat) :
    Preserves Inv (DY.getEntry h : Traceful E) := ComposedWP.Preserves.getEntry h
theorem Preserves.bind {Inv : ExecTrace → Prop} {α β : Type} {x : Traceful α} {f : α → Traceful β}
    (hx : Preserves Inv x) (hf : ∀ a, Preserves Inv (f a)) : Preserves Inv (x >>= f) :=
  ComposedWP.Preserves.bind hx hf
theorem Preserves.receiveMessage {Inv : ExecTrace → Prop} (h : Nat) : Preserves Inv (Network.receiveMessage h) :=
  ComposedWP.Preserves.receiveMessage h
theorem Preserves.getLocalState_tr {Inv : ExecTrace → Prop} (p : Participant) (h : Nat) :
    Preserves Inv (PersistentLocalState.getLocalState p h : Traceful TRState) :=
  ComposedWP.Preserves.getLocalState_tr p h
theorem Preserves.getLocalState_pq {Inv : ExecTrace → Prop} (p : Participant) (h : Nat) :
    Preserves Inv (PersistentLocalState.getLocalState p h : Traceful PQXDHState) :=
  ComposedWP.Preserves.getLocalState_pq p h
theorem Preserves.receiveSignalMsg {Inv : ExecTrace → Prop} (msgH : Nat) : Preserves Inv (receiveSignalMsg msgH) :=
  ComposedWP.Preserves.receiveSignalMsg msgH
theorem Preserves.verifyMacAndDecrypt {Inv : ExecTrace → Prop} (st : TRState) (msg : TRSignalMsg)
    (pqSalt seed : Bytes) : Preserves Inv (verifyMacAndDecrypt st msg pqSalt seed) :=
  ComposedWP.Preserves.verifyMacAndDecrypt st msg pqSalt seed

theorem bind_guardP_at {Inv : ExecTrace → Prop} {α : Type} (p : Prop) [Decidable p] {f : Unit → Traceful α}
    (tr : ExecTrace) (hInv : Inv tr) (hf : p → Inv ((f ()).run tr).2.val) :
    Inv (((_root_.guard p >>= f).run tr).2.val) := by
  unfold _root_.guard; by_cases hp : p
  · simp only [hp, ↓reduceIte, run_pure_bind_snd]; exact hf hp
  · simp only [hp, ↓reduceIte, run_bind_snd, Traceful.run_failure]; exact hInv

theorem receiveMessage_fst (h : Nat) (tr : ExecTrace) : ((Network.receiveMessage h).run tr).1 =
    match (tr.at? h : Option NetEntry) with | some ⟨msg⟩ => some msg | none => none := by
  simp only [DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1]; rw [run_bind_fst, Traceful.run_mk]
  rcases (tr.at? h : Option NetEntry) with _ | ⟨⟨msg⟩⟩
  · rfl
  · dsimp only; rw [Traceful.run_pure]

theorem receiveMessage_snd (h : Nat) (tr : ExecTrace) : ((Network.receiveMessage h).run tr).2.val = tr :=
  Preserves.receiveMessage (Inv := fun t => t = tr) h tr rfl

theorem bind_receiveMessage_at {Inv : ExecTrace → Prop} {α : Type} (h : Nat) {f : Bytes → Traceful α}
    (tr : ExecTrace) (hInv : Inv tr)
    (hf : ∀ msg, NetMsgAt msg h tr → msg.AttackerKnows tr → Inv ((f msg).run tr).2.val) :
    Inv (((Network.receiveMessage h >>= f).run tr).2.val) := by
  rw [run_bind_snd, receiveMessage_fst, receiveMessage_snd]
  rcases he : (tr.at? h : Option NetEntry) with _ | ⟨⟨msg⟩⟩
  · exact hInv
  · exact hf msg he (NetMsgAt.attackerKnows he)

theorem getLocalState_tr_fst (me : Participant) (stH : Nat) (tr : ExecTrace) :
    ((PersistentLocalState.getLocalState me stH : Traceful TRState).run tr).1 =
      match (tr.at? stH : Option TRStEntry) with | some ⟨⟨p, st⟩⟩ => if p = me then some st else none | none => none :=
  ComposedWP.getLocalState_tr_fst me stH tr

theorem getLocalState_tr_snd (me : Participant) (stH : Nat) (tr : ExecTrace) :
    ((PersistentLocalState.getLocalState me stH : Traceful TRState).run tr).2.val = tr :=
  ComposedWP.getLocalState_tr_snd me stH tr

theorem bind_getLocalState_tr_at {Inv : ExecTrace → Prop} {α : Type}
    (me : Participant) (stH : Nat) {f : TRState → Traceful α} (tr : ExecTrace) (hInv : Inv tr)
    (hf : ∀ st, TRStateStoredAt me st stH tr → Inv ((f st).run tr).2.val) :
    Inv (((PersistentLocalState.getLocalState me stH >>= f).run tr).2.val) := by
  rw [run_bind_snd, getLocalState_tr_fst, getLocalState_tr_snd]
  rcases he : (tr.at? stH : Option TRStEntry) with _ | ⟨⟨p, st⟩⟩
  · exact hInv
  · dsimp only; by_cases hp : p = me
    · subst hp; simp only [↓reduceIte]; exact hf st he
    · simp only [hp, ↓reduceIte]; exact hInv

theorem getLocalState_pq_fst (me : Participant) (stH : Nat) (tr : ExecTrace) :
    ((PersistentLocalState.getLocalState me stH : Traceful PQXDHState).run tr).1 =
      match (tr.at? stH : Option PQXDHStEntry) with | some ⟨⟨p, st⟩⟩ => if p = me then some st else none | none => none := by
  simp only [getLocalState_eq_1, getGlobalState_eq_1, DY.getEntry_eq_1]
  rw [run_bind_fst, run_bind_fst, run_bind_snd, Traceful.run_mk]
  rcases (tr.at? stH : Option PQXDHStEntry) with _ | ⟨⟨p, st⟩⟩
  · rfl
  · dsimp only; rw [Traceful.run_pure]; dsimp only; unfold _root_.guard
    by_cases hp : p = me
    · simp only [hp, ↓reduceIte, run_bind_fst, Traceful.run_pure]
    · simp only [hp, ↓reduceIte, run_bind_fst, Traceful.run_failure]

theorem getLocalState_pq_snd (me : Participant) (stH : Nat) (tr : ExecTrace) :
    ((PersistentLocalState.getLocalState me stH : Traceful PQXDHState).run tr).2.val = tr :=
  Preserves.getLocalState_pq (Inv := fun t => t = tr) me stH tr rfl

theorem verifyMacAndDecrypt_trace (st : TRState) (msg : TRSignalMsg) (pqSalt seed : Bytes) (tr : ExecTrace) :
    ((verifyMacAndDecrypt st msg pqSalt seed).run tr).2.val = tr :=
  Preserves.verifyMacAndDecrypt (Inv := fun t => t = tr) st msg pqSalt seed tr rfl

theorem bind_getKey_at {Inv : ExecTrace → Prop} {α : Type}
    (p : Participant) (stateIdx : Nat) (kind : KeyKind) {f : Bytes → Traceful α} (tr : ExecTrace) (hInv : Inv tr)
    (hf : ∀ sk, PQXDHStoredAt tr p { kind, sk } stateIdx → Inv ((f sk).run tr).2.val) :
    Inv (((getKey p stateIdx kind >>= f).run tr).2.val) := by
  unfold DY.Libsignal.PQXDH.getKey
  rw [run_bind_assoc_snd, run_bind_snd, getLocalState_pq_fst, getLocalState_pq_snd]
  rcases he : (tr.at? stateIdx : Option PQXDHStEntry) with _ | ⟨⟨q, ⟨k, sk⟩⟩⟩
  · exact hInv
  · dsimp only; by_cases hq : q = p
    · subst hq; simp only [↓reduceIte, run_bind_assoc_snd]
      exact bind_guardP_at (k = kind) tr hInv fun hk => by subst hk; exact hf sk he
    · simp only [hq, ↓reduceIte]; exact hInv

theorem bind_lookupIdentity_at {Inv : ExecTrace → Prop} {α : Type}
    (p : Participant) (regIdx : Nat) {f : Bytes × Bytes → Traceful α} (tr : ExecTrace) (hInv : Inv tr)
    (hf : ∀ ikPk vkPk honest, tr.EventLoggedAt (PQXDHEvent.IdentityRegistered p ikPk vkPk honest) regIdx →
      Inv ((f (ikPk, vkPk)).run tr).2.val) :
    Inv (((lookupIdentity p regIdx >>= f).run tr).2.val) := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  rw [run_bind_assoc_snd, run_bind_snd, DY.getEntry_eq_1, Traceful.run_mk]; dsimp only
  rcases he : (tr.at? regIdx : Option PQXDHEntry) with _ | ⟨⟨ev⟩⟩
  · exact hInv
  · cases ev with
    | IdentityRegistered p' ikPk vkPk honest =>
      dsimp only; rw [run_bind_assoc_snd]
      refine bind_guardP_at (p' = p) tr hInv fun hp => ?_
      subst hp; rw [run_pure_bind_snd]; exact hf ikPk vkPk honest ((DY.Trace.EventLoggedAt_eq_1 _ _ _).mpr he)
    | _ => dsimp only; rw [run_bind_snd, Traceful.run_failure]; exact hInv

/-- Output record of `aliceHandshake` starting at trace `tr` (draws `ek` at `tr.length` and KEM
randomness `e` at `tr.length + 1`). -/
@[expose] def aliceOut (tr : ExecTrace) (ikA ikBPk spkPk pqPk : Bytes) (opk : Option Bytes) :
    AliceHandshakeOut :=
  let ek := mkRand tr.length 32
  let e := mkRand (tr.length + 1) 32
  { ikA := dhPk ikA, ikB := ikBPk, spk := spkPk, pqpk := pqPk, opk, ek := dhPk ek,
    ct := (aliceAgreement ikA ek ikBPk spkPk pqPk opk e).1,
    keys := (aliceAgreement ikA ek ikBPk spkPk pqPk opk e).2 }

@[expose] def aliceHandshakeJp (ikA ikB spk pqpk : Bytes) (opk : Option Bytes) : Traceful AliceHandshakeOut := do
  let ek ← Random.genRand 32
  guard (!x25519LowOrder spk)
  guard (opk.all fun o => !x25519LowOrder o)
  let entropy ← Random.genRand 32
  let (ct, keys) := aliceAgreement ikA ek ikB spk pqpk opk entropy
  pure { ikA := dhPk ikA, ikB, spk, pqpk, opk, ek := dhPk ek, ct, keys }

theorem bind_aliceHandshakeJp_at {Inv : ExecTrace → Prop} {α : Type} (ikA ikB spk pqpk : Bytes) (opk : Option Bytes)
    {f : AliceHandshakeOut → Traceful α} (tr : ExecTrace) (habort : Inv (tr.append (RndE 32)))
    (hf : x25519LowOrder spk = false → (opk.all fun o => !x25519LowOrder o) = true →
      Inv ((f (aliceOut tr ikA ikB spk pqpk opk)).run ((tr.append (RndE 32)).append (RndE 32))).2.val) :
    Inv (((aliceHandshakeJp ikA ikB spk pqpk opk >>= f).run tr).2.val) := by
  unfold aliceHandshakeJp
  rw [run_bind_assoc_snd, run_genRand_bind_snd, run_bind_assoc_snd]
  refine bind_guardP_at _ _ habort fun hlo1 => ?_
  rw [run_bind_assoc_snd]; refine bind_guardP_at _ _ habort fun hlo2 => ?_
  rw [run_bind_assoc_snd, run_genRand_bind_snd, run_pure_bind_snd, ComposedWP.append_len]
  exact hf (by revert hlo1; cases x25519LowOrder spk <;> decide) hlo2

theorem bind_aliceHandshake_at {Inv : ExecTrace → Prop} {α : Type}
    (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles)
    {f : AliceHandshakeOut → Traceful α} (tr : ExecTrace) (hInv : Inv tr) (habort : Inv (tr.append (RndE 32)))
    (hf : ∀ (ikA ikB vkB spk spkSig pqpk pqpkSig : Bytes) (opk : Option Bytes) (honest : Bool),
      PQXDHStoredAt tr a { kind := .identity, sk := ikA } idStateIdx →
      tr.EventLoggedAt (PQXDHEvent.IdentityRegistered b ikB vkB honest) regIdxB →
      NetMsgAt spk bh.spk tr → NetMsgAt spkSig bh.spkSig tr →
      NetMsgAt pqpk bh.pqpk tr → NetMsgAt pqpkSig bh.pqpkSig tr →
      Signature.verify vkB (encodeEC spk) spkSig = true →
      Signature.verify vkB (encodeKEM pqpk) pqpkSig = true →
      (∀ o, opk = some o → ∃ idx, bh.opk = some idx ∧ NetMsgAt o idx tr) →
      x25519LowOrder spk = false → (opk.all fun o => !x25519LowOrder o) = true →
      Inv ((f (aliceOut tr ikA ikB spk pqpk opk)).run ((tr.append (RndE 32)).append (RndE 32))).2.val) :
    Inv (((aliceHandshake a b idStateIdx regIdxB bh >>= f).run tr).2.val) := by
  unfold DY.Libsignal.PQXDH.aliceHandshake; rw [run_bind_assoc_snd]
  refine bind_getKey_at a idStateIdx .identity tr hInv fun ikA hstA => ?_; rw [run_bind_assoc_snd]
  refine bind_lookupIdentity_at b regIdxB tr hInv fun ikB vkB honest hregB => ?_; rw [run_bind_assoc_snd]
  refine bind_receiveMessage_at bh.spk tr hInv fun spk hspk _ => ?_; rw [run_bind_assoc_snd]
  refine bind_receiveMessage_at bh.spkSig tr hInv fun spkSig hspkSig _ => ?_; rw [run_bind_assoc_snd]
  refine bind_receiveMessage_at bh.pqpk tr hInv fun pqpk hpq _ => ?_; rw [run_bind_assoc_snd]
  refine bind_receiveMessage_at bh.pqpkSig tr hInv fun pqpkSig hpqSig _ => ?_; rw [run_bind_assoc_snd]
  refine bind_guardP_at _ tr hInv fun hv1 => ?_; rw [run_bind_assoc_snd]
  refine bind_guardP_at _ tr hInv fun hv2 => ?_
  rcases hbh : bh.opk with _ | opkIdx
  · change Inv ((((Pure.pure none : Traceful (Option Bytes)) >>= aliceHandshakeJp ikA ikB spk pqpk >>= f).run tr).2.val)
    rw [run_bind_assoc_snd, run_pure_bind_snd]
    exact bind_aliceHandshakeJp_at ikA ikB spk pqpk none tr habort fun hlow _ =>
      hf ikA ikB vkB spk spkSig pqpk pqpkSig none honest hstA hregB hspk hspkSig hpq hpqSig hv1 hv2
        (fun _ h => nomatch h) hlow rfl
  · change Inv ((((Network.receiveMessage opkIdx >>= fun o =>
        (Pure.pure (some o) : Traceful (Option Bytes)) >>= aliceHandshakeJp ikA ikB spk pqpk) >>= f).run tr).2.val)
    rw [run_bind_assoc_snd]
    refine bind_receiveMessage_at opkIdx tr hInv fun o hopk _ => ?_
    rw [run_bind_assoc_snd, run_pure_bind_snd]
    exact bind_aliceHandshakeJp_at ikA ikB spk pqpk (some o) tr habort fun hlow hlo2 =>
      hf ikA ikB vkB spk spkSig pqpk pqpkSig (some o) honest hstA hregB hspk hspkSig hpq hpqSig hv1 hv2
        (fun o' ho' => ⟨opkIdx, hbh, Option.some.inj ho' ▸ hopk⟩) hlow hlo2

theorem bind_bobHandshake_at {Inv : ExecTrace → Prop} {α : Type}
    (b a : Participant) (kh : BobKeyHandles) (regIdxA ekIdx ctIdx : Nat)
    {f : BobHandshakeOut → Traceful α} (tr : ExecTrace) (hInv : Inv tr)
    (hf : ∀ (ikB spkSk pqsk : Bytes) (opkSk : Option Bytes)
      (ikA vkA ek ct : Bytes) (honest : Bool) (keys : HandshakeKeys),
      PQXDHStoredAt tr b { kind := .identity, sk := ikB } kh.ik →
      PQXDHStoredAt tr b { kind := .signedPrekey, sk := spkSk } kh.spk →
      PQXDHStoredAt tr b { kind := .pqPrekey, sk := pqsk } kh.pqspk →
      (kh.opk = none ∧ opkSk = none ∨ ∃ idx o, kh.opk = some idx ∧ opkSk = some o ∧
          PQXDHStoredAt tr b { kind := .oneTimePrekey, sk := o } idx) →
      tr.EventLoggedAt (PQXDHEvent.IdentityRegistered a ikA vkA honest) regIdxA →
      NetMsgAt ek ekIdx tr → NetMsgAt ct ctIdx tr → isCanonicalKey ek = true →
      bobAgreement ikB spkSk pqsk opkSk ikA ek ct = some keys →
      Inv ((f { ikB := dhPk ikB, ikA, spk := dhPk spkSk, pqpk := kemPk pqsk, opk := opkSk.map dhPk,
                ek, ct, spkSk, keys }).run tr).2.val) :
    Inv (((bobHandshake b a kh regIdxA ekIdx ctIdx >>= f).run tr).2.val) := by
  unfold DY.Libsignal.PQXDH.bobHandshake; rw [run_bind_assoc_snd]
  refine bind_getKey_at b kh.ik .identity tr hInv fun ikB hik => ?_; rw [run_bind_assoc_snd]
  refine bind_getKey_at b kh.spk .signedPrekey tr hInv fun spkSk hspk => ?_; rw [run_bind_assoc_snd]
  refine bind_getKey_at b kh.pqspk .pqPrekey tr hInv fun pqsk hpq => ?_
  have htail : ∀ (opkSk : Option Bytes),
      (kh.opk = none ∧ opkSk = none ∨ ∃ idx o, kh.opk = some idx ∧ opkSk = some o ∧
          PQXDHStoredAt tr b { kind := .oneTimePrekey, sk := o } idx) →
      Inv ((((do
        let (ikA, _) ← lookupIdentity a regIdxA
        let ek ← Network.receiveMessage ekIdx
        let ct ← Network.receiveMessage ctIdx
        guard (isCanonicalKey ek = true)
        match bobAgreement ikB spkSk pqsk opkSk ikA ek ct with
        | some keys =>
          pure ({ ikB := dhPk ikB, ikA := ikA, spk := dhPk spkSk, pqpk := kemPk pqsk,
                  opk := opkSk.map dhPk, ek := ek, ct := ct, spkSk := spkSk, keys := keys } : BobHandshakeOut)
        | none => failure) : Traceful BobHandshakeOut) >>= f).run tr).2.val := fun opkSk hopk => by
    rw [run_bind_assoc_snd]; refine bind_lookupIdentity_at a regIdxA tr hInv fun ikA vkA honest hregA => ?_
    rw [run_bind_assoc_snd]; refine bind_receiveMessage_at ekIdx tr hInv fun ek hek _ => ?_
    rw [run_bind_assoc_snd]; refine bind_receiveMessage_at ctIdx tr hInv fun ct hct _ => ?_
    rw [run_bind_assoc_snd]; refine bind_guardP_at _ tr hInv fun hcan => ?_
    rcases hagree : bobAgreement ikB spkSk pqsk opkSk ikA ek ct with _ | keys
    · dsimp only; rw [run_bind_snd, Traceful.run_failure]; exact hInv
    · dsimp only; rw [run_pure_bind_snd]
      exact hf ikB spkSk pqsk opkSk ikA vkA ek ct honest keys hik hspk hpq hopk hregA hek hct hcan hagree
  rcases hopkH : kh.opk with _ | opkIdx
  · dsimp only; rw [run_bind_assoc_snd, run_pure_bind_snd]; exact htail none (.inl ⟨hopkH, rfl⟩)
  · dsimp only; rw [run_bind_assoc_snd]
    refine bind_getKey_at b opkIdx .oneTimePrekey tr hInv fun o hopkSt => ?_
    rw [run_bind_assoc_snd, run_pure_bind_snd]; exact htail (some o) (.inr ⟨opkIdx, o, hopkH, rfl, hopkSt⟩)

/-! ## Composed Reachability Step and Induction Principle -/

theorem Preserves.composed_step {Inv : ExecTrace → Prop}
    (hNet : ∀ (msg : Bytes) (tr : ExecTrace), msg.AttackerKnows tr → Inv tr → Inv (tr.append (NetE msg)))
    (hRegId : ∀ p, Preserves Inv (registerIdentity p))
    (hRegCorrupt : ∀ p skIdx, Preserves Inv (registerCorruptIdentity p skIdx))
    (hGenSpk : ∀ b idStateIdx, Preserves Inv (genSignedPrekey b idStateIdx))
    (hGenPq : ∀ b idStateIdx, Preserves Inv (genPQPrekey b idStateIdx))
    (hGenOpk : ∀ b, Preserves Inv (genOneTimePrekey b))
    (hAliceStart : ∀ a b idStateIdx regIdxB bh, Preserves Inv (aliceStart a b idStateIdx regIdxB bh))
    (hBobStart : ∀ b a kh regIdxA mh pqIdx spqrMsgIdx, Preserves Inv (bobStart b a kh regIdxA mh pqIdx spqrMsgIdx))
    (hMsgEnc : ∀ me stH coinsLen pqIdx, Preserves Inv (messageEncrypt me stH coinsLen pqIdx))
    (hMsgEncAbort : ∀ me stH, Preserves Inv (messageEncryptAbort me stH))
    (hMsgDec : ∀ me stH msgH pqIdx spqrMsgIdx, Preserves Inv (messageDecrypt me stH msgH pqIdx spqrMsgIdx))
    (hMsgDecSkip : ∀ me stH msgH evH pqIdx spqrMsgIdx,
      Preserves Inv (messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx))
    (hExpKey : ∀ me stH k, Preserves Inv (exposeKey me stH k))
    (hExpSpqr : ∀ me stH, Preserves Inv (exposeSpqr me stH)) (hExpSkip : ∀ evH, Preserves Inv (exposeSkipped evH))
    (hCompIk : ∀ p stateIdx, Preserves Inv (compromiseIK p stateIdx))
    (hCompSpk : ∀ b stateIdx, Preserves Inv (compromiseSPK b stateIdx))
    (hCompPq : ∀ b stateIdx, Preserves Inv (compromisePQSPK b stateIdx))
    (hCompOpk : ∀ b stateIdx, Preserves Inv (compromiseOPK b stateIdx)) (hBreakDh : Preserves Inv breakDH)
    (hBreakKem : Preserves Inv breakKEM) (hInvDh : ∀ msgIdx, Preserves Inv (invertDH msgIdx))
    (hInvKem : ∀ msgIdx, Preserves Inv (invertKEM msgIdx)) (input : reachability.Input) (tr : ExecTrace)
    (hPre : reachability.PreCond input tr) (hInv : Inv tr) :
    Inv (((reachability.step input).snd).run tr).2.val :=
  ComposedWP.Preserves.composed_step hNet hRegId hRegCorrupt hGenSpk hGenPq hGenOpk hAliceStart hBobStart
    hMsgEnc hMsgEncAbort hMsgDec hMsgDecSkip hExpKey hExpSpqr hExpSkip hCompIk hCompSpk hCompPq hCompOpk
    hBreakDh hBreakKem hInvDh hInvKem input tr hPre hInv

/-- Induction principle for traces reachable under `Composed.reachability`. -/
theorem composed_reachable_induction {Inv : ExecTrace → Prop} (hBase : Inv Trace.nil)
    (hNet : ∀ (msg : Bytes) (tr : ExecTrace), msg.AttackerKnows tr → Inv tr → Inv (tr.append (NetE msg)))
    (hRegId : ∀ p, Preserves Inv (registerIdentity p))
    (hRegCorrupt : ∀ p skIdx, Preserves Inv (registerCorruptIdentity p skIdx))
    (hGenSpk : ∀ b idStateIdx, Preserves Inv (genSignedPrekey b idStateIdx))
    (hGenPq : ∀ b idStateIdx, Preserves Inv (genPQPrekey b idStateIdx))
    (hGenOpk : ∀ b, Preserves Inv (genOneTimePrekey b))
    (hAliceStart : ∀ a b idStateIdx regIdxB bh, Preserves Inv (aliceStart a b idStateIdx regIdxB bh))
    (hBobStart : ∀ b a kh regIdxA mh pqIdx spqrMsgIdx, Preserves Inv (bobStart b a kh regIdxA mh pqIdx spqrMsgIdx))
    (hMsgEnc : ∀ me stH coinsLen pqIdx, Preserves Inv (messageEncrypt me stH coinsLen pqIdx))
    (hMsgEncAbort : ∀ me stH, Preserves Inv (messageEncryptAbort me stH))
    (hMsgDec : ∀ me stH msgH pqIdx spqrMsgIdx, Preserves Inv (messageDecrypt me stH msgH pqIdx spqrMsgIdx))
    (hMsgDecSkip : ∀ me stH msgH evH pqIdx spqrMsgIdx,
      Preserves Inv (messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx))
    (hExpKey : ∀ me stH k, Preserves Inv (exposeKey me stH k))
    (hExpSpqr : ∀ me stH, Preserves Inv (exposeSpqr me stH)) (hExpSkip : ∀ evH, Preserves Inv (exposeSkipped evH))
    (hCompIk : ∀ p stateIdx, Preserves Inv (compromiseIK p stateIdx))
    (hCompSpk : ∀ b stateIdx, Preserves Inv (compromiseSPK b stateIdx))
    (hCompPq : ∀ b stateIdx, Preserves Inv (compromisePQSPK b stateIdx))
    (hCompOpk : ∀ b stateIdx, Preserves Inv (compromiseOPK b stateIdx)) (hBreakDh : Preserves Inv breakDH)
    (hBreakKem : Preserves Inv breakKEM) (hInvDh : ∀ msgIdx, Preserves Inv (invertDH msgIdx))
    (hInvKem : ∀ msgIdx, Preserves Inv (invertKEM msgIdx))
    {tr : ExecTrace} (hReach : tr.Reachable reachability) : Inv tr := by
  induction hReach with
  | Base => exact hBase
  | Step input hPre _ ih =>
    exact Preserves.composed_step hNet hRegId hRegCorrupt hGenSpk hGenPq hGenOpk
      hAliceStart hBobStart hMsgEnc hMsgEncAbort hMsgDec hMsgDecSkip
      hExpKey hExpSpqr hExpSkip hCompIk hCompSpk hCompPq hCompOpk
      hBreakDh hBreakKem hInvDh hInvKem input _ hPre ih

/-! ## Shared Monadic Stepping Helpers (`CompRun`) -/

namespace CompRun

theorem run_logEvent_bind_snd {Ev α : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    (ev : Ev) (f : Unit → Traceful α) (tr : ExecTrace) :
    ((ProtocolEvent.logEvent ev >>= f).run tr).2.val =
      ((f ()).run (tr.append ({ ev := ev } : ProtocolEvent.ExecEntryT Ev))).2.val := by
  rw [DY.ProtocolEvent.logEvent_eq_1, run_bind_assoc_snd, run_bind_snd, DY.appendEntry_eq_1,
    Traceful.run_mk, run_pure_bind_snd]

theorem run_sendMessage_snd (msg : Bytes) (tr : ExecTrace) :
    ((Network.sendMessage msg).run tr).2.val = tr.append (NetE msg) := by
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_mk]

theorem run_sendMessage_bind_snd {α : Type} (msg : Bytes) (f : Nat → Traceful α) (tr : ExecTrace) :
    ((Network.sendMessage msg >>= f).run tr).2.val = ((f tr.length).run (tr.append (NetE msg))).2.val := by
  rw [DY.Network.sendMessage_eq_1, run_bind_snd, DY.appendEntry_eq_1, Traceful.run_mk]

theorem run_storeLocalState_snd {St : Type} [ExecTraceTypes.Has (PersistentLocalState.State.ExecEntryT St)]
    (p : Participant) (st : St) (tr : ExecTrace) :
    ((PersistentLocalState.storeLocalState p st).run tr).2.val =
      tr.append (PersistentGlobalState.State.ExecEntryT.mk
        ({ participant := p, state := st } : PersistentLocalState.LocalState St)) := by
  rw [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, Traceful.run_mk]

theorem run_storeLocalState_bind_snd {St α : Type} [ExecTraceTypes.Has (PersistentLocalState.State.ExecEntryT St)]
    (p : Participant) (st : St) (f : Nat → Traceful α) (tr : ExecTrace) :
    ((PersistentLocalState.storeLocalState p st >>= f).run tr).2.val =
      ((f tr.length).run (tr.append (PersistentGlobalState.State.ExecEntryT.mk
        ({ participant := p, state := st } : PersistentLocalState.LocalState St)))).2.val := by
  rw [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    run_bind_snd, DY.appendEntry_eq_1, Traceful.run_mk]

theorem run_traceLength_bind_snd {α : Type} (f : Nat → Traceful α) (tr : ExecTrace) :
    ((traceLength >>= f).run tr).2.val = ((f tr.length).run tr).2.val := by
  unfold DY.Libsignal.TripleRatchet.traceLength; rw [run_bind_snd, Traceful.run_mk]

theorem run_logMessageKeyAndStore_snd (me : Participant) (s : SessionInfo) (dir : KeyDir)
    (seed pqSalt : Bytes) (n : UInt32) (rIdx parIdx : Nat) (st : TRState) (tr : ExecTrace) :
    ((logMessageKeyAndStore me s dir seed pqSalt n rIdx parIdx st).run tr).2.val =
      (tr.append (TREvE (.MessageKey s dir seed pqSalt n rIdx parIdx))).append (TRStE me st) := by
  unfold DY.Libsignal.TripleRatchet.logMessageKeyAndStore
  rw [run_logEvent_bind_snd, run_storeLocalState_snd]

theorem run_logMessageKeyAndStore_bind_snd {α : Type} (me : Participant) (s : SessionInfo)
    (dir : KeyDir) (seed pqSalt : Bytes) (n : UInt32) (rIdx parIdx : Nat) (st : TRState)
    (f : Nat → Traceful α) (tr : ExecTrace) :
    ((logMessageKeyAndStore me s dir seed pqSalt n rIdx parIdx st >>= f).run tr).2.val =
      ((f (tr.append (TREvE (.MessageKey s dir seed pqSalt n rIdx parIdx))).length).run
        ((tr.append (TREvE (.MessageKey s dir seed pqSalt n rIdx parIdx))).append (TRStE me st))).2.val := by
  unfold DY.Libsignal.TripleRatchet.logMessageKeyAndStore
  rw [run_bind_assoc_snd, run_logEvent_bind_snd, run_storeLocalState_bind_snd]

theorem bind_guardOnTrace_at {Inv : ExecTrace → Prop} {α : Type} (p : ExecTrace → Bool)
    {f : Unit → Traceful α} (tr : ExecTrace) (hInv : Inv tr) (hf : p tr = true → Inv ((f ()).run tr).2.val) :
    Inv (((DY.Libsignal.PQXDH.guardTrace p >>= f).run tr).2.val) := by
  rw [run_bind_snd]; unfold DY.Libsignal.PQXDH.guardTrace; rw [Traceful.run_mk]; dsimp only
  cases hp : p tr
  · exact hInv
  · exact hf hp

theorem bind_guardTrace_at {Inv : ExecTrace → Prop} {α : Type} (p : ExecTrace → Bool)
    {f : Unit → Traceful α} (tr : ExecTrace) (hInv : Inv tr) (hf : p tr = true → Inv ((f ()).run tr).2.val) :
    Inv (((DY.Libsignal.TripleRatchet.guardTrace p >>= f).run tr).2.val) := by
  rw [run_bind_snd]; unfold DY.Libsignal.TripleRatchet.guardTrace; rw [Traceful.run_mk]; dsimp only
  cases hp : p tr
  · exact hInv
  · exact hf hp

theorem bind_verifyMacAndDecrypt_at {Inv : ExecTrace → Prop} {α : Type}
    (st : TRState) (msg : TRSignalMsg) (pqSalt seed : Bytes) {f : Bytes → Traceful α}
    (tr : ExecTrace) (hInv : Inv tr)
    (hf : ∀ m, ((verifyMacAndDecrypt st msg pqSalt seed).run tr).1 = some m → Inv ((f m).run tr).2.val) :
    Inv (((verifyMacAndDecrypt st msg pqSalt seed >>= f).run tr).2.val) := by
  rw [run_bind_snd, verifyMacAndDecrypt_trace]
  rcases hm : ((verifyMacAndDecrypt st msg pqSalt seed).run tr).1 with _ | m
  · exact hInv
  · exact hf m hm

end CompRun

end Symbolic.Swarm.COMPOSED.CompTrace
