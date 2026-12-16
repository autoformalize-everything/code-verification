/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Security.Model
public import Symbolic.Proofs.DyWP.Init -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.ModelProofDefs
import Init.Data.String
import DY.ALaCarte.Basic
import DY.ALaCarte.Ordering
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Sign

/-!
# Shared Trace, Snapshot, KDF-Separation, and Monadic WP Combinators for `DY.Libsignal.Composed`

Eliminates repeated trace-append, `at?`, `EventLoggedAt`, `isCurrentSnapshot`, `anyEventOnTrace`,
key-shape, and `Preserves`/`PreservesWith` weakest-precondition boilerplate across
`Symbolic/Proofs/Tests/` and `Symbolic/Proofs/Swarm/COMPOSED/`.
-/

set_option autoImplicit false

public section

namespace Symbolic.Proofs.DyWP.ComposedWP

open DY DY.Comparse DY.Literal DY.Concat DY.DiffieHellman DY.KdfExtract DY.X25519 DY.Spqr
open DY.Libsignal DY.Libsignal.Composed DY.Libsignal.Composed.Security
open DY.Libsignal.TripleRatchet
  (SessionInfo createChain kdfCk hmac hkdfBlock1 hkdfBlock2 lit TRState TREvent TRSignalMsg
   receiveSignalMsg verifyMacAndDecrypt logSkippedKeys traceLength messageEncrypt messageEncryptAbort
   messageDecrypt messageDecryptSkipped exposeKey exposeSpqr exposeSkipped)
open DY.Libsignal.PQXDH
  (PQXDHState PQXDHEvent KeyKind HandshakeKeys HandshakeKeysAt BundleHandles BobKeyHandles
   AliceHandshakeOut BobHandshakeOut pqxdhKdf pqxdhLabel getKey lookupIdentity bobAgreement
   aliceHandshake bobHandshake registerIdentity registerCorruptIdentity genSignedPrekey genPQPrekey
   genOneTimePrekey compromiseIK compromiseSPK compromisePQSPK compromiseOPK breakDH breakKEM invertDH
   invertKEM)

/-! ## 1. Composed Trace Entry Shorthands -/

abbrev NetEntry : Type := Network.ExecEntryT
abbrev RndEntry : Type := Random.ExecEntryT
abbrev TREntry : Type := ProtocolEvent.ExecEntryT TREvent
abbrev PQXDHEntry : Type := ProtocolEvent.ExecEntryT PQXDHEvent
abbrev CEntry : Type := ProtocolEvent.ExecEntryT ComposedEvent
abbrev TRStEntry : Type :=
  PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)
abbrev PQXDHStEntry : Type :=
  PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState PQXDHState)

abbrev NetE (msg : Bytes) : NetEntry := ⟨msg⟩
abbrev RndE (n : Nat) : RndEntry := ⟨n⟩
abbrev EvT (ev : TREvent) : TREntry := ⟨ev⟩
abbrev EvP (ev : PQXDHEvent) : PQXDHEntry := ⟨ev⟩
abbrev EvC (ev : ComposedEvent) : CEntry := ⟨ev⟩
abbrev StT (me : Participant) (st : TRState) : TRStEntry :=
  ⟨({ participant := me, state := st } : PersistentLocalState.LocalState TRState)⟩
abbrev StP (me : Participant) (st : PQXDHState) : PQXDHStEntry :=
  ⟨({ participant := me, state := st } : PersistentLocalState.LocalState PQXDHState)⟩

/-! ## 2. Trace Length, Prefix, Lookup, and Event Algebra -/

@[dylean_trace_simps] theorem nil_len : (Trace.nil : ExecTrace).length = 0 :=
  DY.Trace.length_eq_1

@[dylean_trace_simps] theorem append_len {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).length = tr.length + 1 := by
  simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

theorem le_append_of_le {E : Type} [ExecTraceTypes.Has E] {t1 t2 : ExecTrace}
    (h : t1 ≤ t2) (e : E) : t1 ≤ t2.append e :=
  Trace.le_trans _ _ _ h (Trace.append_le t2 e)

theorem le_append2 {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    {t1 t2 : ExecTrace} (h : t1 ≤ t2) (e1 : E1) (e2 : E2) :
    t1 ≤ (t2.append e1).append e2 :=
  le_append_of_le (le_append_of_le h e1) e2

theorem proj_inj_eq {E : Type} [ExecTraceTypes.Has E] (e : E) :
    (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = some e := by
  rw [TraceEntryHas.inj_proj_eq]

theorem at?_mono {E : Type} [ExecTraceTypes.Has E] {t1 t2 : ExecTrace} {i : Nat} {x : E}
    (hle : t1 ≤ t2) (h : t1.at? i = some x) : t2.at? i = some x := by
  have := Trace.at?_le (EntryT := E) t1 t2 i hle
  rwa [h] at this

theorem at?_append_at {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) {i : Nat}
    (hi : tr.length = i) : (tr.append e).at? i = some e := by
  subst hi; exact Trace.at?_append tr e

theorem at?_append_self_proj {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) :
    ((tr.append e).at? tr.length : Option E2) =
      TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) := by
  rw [DY.Trace.append_eq_1]
  have hlt : tr.length < (tr.snoc (TraceEntryHas.inj e)).length := by
    simp only [DY.Trace.length_eq_2, Nat.lt_succ_self]
  simp only [Trace.at?, hlt, ↓reduceDIte, DY.Trace.at_eq_2]

theorem at?_append_of_lt {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) {i : Nat} (hi : i < tr.length) :
    ((tr.append e).at? i : Option E2) = (tr.at? i : Option E2) := by
  have hi' : i < (tr.append e).length := by rw [append_len]; omega
  simp only [Trace.at?, hi, hi', ↓reduceDIte]
  rw [← Trace.at_le tr (tr.append e) i hi (Trace.append_le tr e)]

theorem at?_append_cases {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    {tr : ExecTrace} {e : E1} {x : E2} {i : Nat}
    (h : ((tr.append e).at? i : Option E2) = some x) :
    (i < tr.length ∧ (tr.at? i : Option E2) = some x) ∨
    (i = tr.length ∧
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E2) = some x) := by
  have hlt : i < (tr.append e).length := by
    have := Trace.at?_eq_some_implies_length_le (EntryT := E2) (tr.append e) i
    rw [h] at this; exact this
  have hlen : (tr.append e).length = tr.length + 1 := append_len tr e
  rcases (show i < tr.length ∨ i = tr.length by omega) with hi | rfl
  · rw [at?_append_of_lt tr e hi] at h; exact .inl ⟨hi, h⟩
  · simp only [Trace.at?, hlt, ↓reduceDIte] at h
    simp only [DY.Trace.append_eq_1, DY.Trace.at_eq_2, ↓reduceDIte] at h
    exact .inr ⟨rfl, h⟩

theorem eventLoggedAt_of_at? {Ev : Type}
    [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {ev : Ev} {i : Nat}
    (h : tr.at? i = some ({ ev := ev } : ProtocolEvent.ExecEntryT Ev)) :
    tr.EventLoggedAt ev i := by
  rw [DY.Trace.EventLoggedAt_eq_1]; exact h

theorem eventLoggedAt_mono {Ev : Type}
    [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {t1 t2 : ExecTrace} {ev : Ev} {i : Nat}
    (hle : t1 ≤ t2) (h : t1.EventLoggedAt ev i) : t2.EventLoggedAt ev i := by
  rw [DY.Trace.EventLoggedAt_eq_1] at h ⊢; exact at?_mono hle h

theorem messageSentAt_of_at? {tr : ExecTrace} {b : Bytes} {i : Nat}
    (h : tr.at? i = some (NetE b)) : tr.MessageSentAt b i := by
  rw [DY.Trace.MessageSentAt_eq_1]; exact h

theorem append1_ev_at {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    (tr : ExecTrace) (ev : Ev) {i : Nat} (hi : tr.length = i) :
    (tr.append ({ ev := ev } : ProtocolEvent.ExecEntryT Ev)).EventLoggedAt ev i :=
  eventLoggedAt_of_at? (at?_append_at tr _ hi)

theorem append2_ev_at {Ev E : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    [ExecTraceTypes.Has E] (tr : ExecTrace) (ev : Ev) (x : E) {i : Nat} (hi : tr.length = i) :
    ((tr.append ({ ev := ev } : ProtocolEvent.ExecEntryT Ev)).append x).EventLoggedAt ev i :=
  eventLoggedAt_mono (Trace.append_le _ _) (append1_ev_at tr ev hi)

theorem append2_snd_at {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e1 : E1) (e2 : E2) {i : Nat} (hi : tr.length + 1 = i) :
    ((tr.append e1).append e2).at? i = some e2 :=
  at?_append_at (tr.append e1) e2 (by rw [append_len, hi])

theorem eventLoggedAt_append_same {Ev : Type}
    [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {ev₀ ev : Ev} {i : Nat}
    (h : (tr.append (⟨ev₀⟩ : ProtocolEvent.ExecEntryT Ev)).EventLoggedAt ev i) :
    (i < tr.length ∧ tr.EventLoggedAt ev i) ∨ (i = tr.length ∧ ev₀ = ev) := by
  rw [DY.Trace.EventLoggedAt_eq_1] at h
  rcases at?_append_cases h with ⟨hi, h⟩ | ⟨rfl, hp⟩
  · rw [← DY.Trace.EventLoggedAt_eq_1] at h; exact .inl ⟨hi, h⟩
  · rw [proj_inj_eq] at hp; injection hp with hp; injection hp with hp; exact .inr ⟨rfl, hp⟩

theorem eventLoggedAt_append_other {E Ev : Type}
    [ExecTraceTypes.Has E] [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {e : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (ProtocolEvent.ExecEntryT Ev)) = none)
    {ev : Ev} {i : Nat} (h : (tr.append e).EventLoggedAt ev i) :
    tr.EventLoggedAt ev i := by
  rw [DY.Trace.EventLoggedAt_eq_1] at h ⊢
  rcases at?_append_cases h with ⟨_, h⟩ | ⟨_, hp⟩
  · exact h
  · rw [hnone] at hp; cases hp

theorem trStateStoredAt_append_same {tr : ExecTrace} {p₀ p : Participant}
    {st₀ st : TRState} {j : Nat}
    (h : ((tr.append (StT p₀ st₀)).at? j : Option TRStEntry) = some (StT p st)) :
    (j < tr.length ∧ (tr.at? j : Option TRStEntry) = some (StT p st)) ∨
    (j = tr.length ∧ p₀ = p ∧ st₀ = st) := by
  rcases at?_append_cases h with ⟨hj, h⟩ | ⟨rfl, hp⟩
  · exact .inl ⟨hj, h⟩
  · rw [proj_inj_eq] at hp; injection hp with hp; injection hp with hp; injection hp with hp1 hp2
    exact .inr ⟨rfl, hp1, hp2⟩

theorem trStateStoredAt_append_other {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none)
    {p : Participant} {st : TRState} {j : Nat}
    (h : ((tr.append e).at? j : Option TRStEntry) = some (StT p st)) :
    (tr.at? j : Option TRStEntry) = some (StT p st) := by
  rcases at?_append_cases h with ⟨_, h⟩ | ⟨_, hp⟩
  · exact h
  · rw [hnone] at hp; cases hp

theorem handshakeKeysAt_append_other {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHEntry) = none)
    {doneIdx : Nat} {keys : HandshakeKeys}
    (h : HandshakeKeysAt (tr.append e) doneIdx keys) :
    HandshakeKeysAt tr doneIdx keys := by
  rcases h with ⟨a, b, ikA, ikB, spk, pqpk, opk, ⟨ek, ct, hev⟩ | ⟨ek, ct, hev⟩⟩
  · exact ⟨a, b, ikA, ikB, spk, pqpk, opk, .inl ⟨ek, ct, eventLoggedAt_append_other hnone hev⟩⟩
  · exact ⟨a, b, ikA, ikB, spk, pqpk, opk, .inr ⟨ek, ct, eventLoggedAt_append_other hnone hev⟩⟩

theorem handshakeKeysAt_append_done {tr : ExecTrace} {ev : PQXDHEvent}
    {doneIdx : Nat} {keys : HandshakeKeys}
    (h : HandshakeKeysAt (tr.append (EvP ev)) doneIdx keys) :
    HandshakeKeysAt tr doneIdx keys ∨
    (doneIdx = tr.length ∧
      ((∃ a b ikA ikB spk pqpk opk ek ct, ev = .AliceDone a b ikA ikB spk pqpk opk ek ct keys) ∨
       (∃ b a ikB ikA spk pqpk opk ek ct, ev = .BobDone b a ikB ikA spk pqpk opk ek ct keys))) := by
  rcases h with ⟨a, b, ikA, ikB, spk, pqpk, opk, ⟨ek, ct, hev⟩ | ⟨ek, ct, hev⟩⟩
  · rcases eventLoggedAt_append_same hev with ⟨_, hev⟩ | ⟨rfl, heq⟩
    · exact .inl ⟨a, b, ikA, ikB, spk, pqpk, opk, .inl ⟨ek, ct, hev⟩⟩
    · exact .inr ⟨rfl, .inl ⟨a, b, ikA, ikB, spk, pqpk, opk, ek, ct, heq⟩⟩
  · rcases eventLoggedAt_append_same hev with ⟨_, hev⟩ | ⟨rfl, heq⟩
    · exact .inl ⟨a, b, ikA, ikB, spk, pqpk, opk, .inr ⟨ek, ct, hev⟩⟩
    · exact .inr ⟨rfl, .inr ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, heq⟩⟩

theorem handshakeKeysAt_append_nonDone {tr : ExecTrace} {ev : PQXDHEvent}
    (hne : ∀ a b ikA ikB spk pqpk opk ek ct keys,
      ev ≠ .AliceDone a b ikA ikB spk pqpk opk ek ct keys ∧
      ev ≠ .BobDone a b ikA ikB spk pqpk opk ek ct keys)
    {doneIdx : Nat} {keys : HandshakeKeys}
    (h : HandshakeKeysAt (tr.append (EvP ev)) doneIdx keys) :
    HandshakeKeysAt tr doneIdx keys := by
  rcases handshakeKeysAt_append_done h with h0 | ⟨_, ⟨a, b, ikA, ikB, spk, pqpk, opk, ek, ct, heq⟩ |
      ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, heq⟩⟩
  · exact h0
  · exact absurd heq (hne a b ikA ikB spk pqpk opk ek ct keys).1
  · exact absurd heq (hne b a ikB ikA spk pqpk opk ek ct keys).2

/-! ## 3. `anyEventOnTrace`, `isCurrentSnapshot`, and Normal-Form Helpers -/

theorem someEventB_nil (p : PQXDHEvent → Bool) :
    (PQXDH.anyEventOnTrace PQXDH.PQXDHEvent) Trace.nil p = false := by
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, nil_len]; rfl

private theorem someEventB_append_of {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (x : E)
    (p : PQXDHEvent → Bool)
    (hlast : ∀ e : PQXDHEntry,
      (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option PQXDHEntry) = some e →
      p e.ev = false)
    (h : (PQXDH.anyEventOnTrace PQXDH.PQXDHEvent) tr p = false) :
    (PQXDH.anyEventOnTrace PQXDH.PQXDHEvent) (tr.append x) p = false := by
  simp only [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?] at h ⊢
  rw [append_len, List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_false_iff]
  refine ⟨List.any_eq_false.mpr fun i hi => ?_, ?_⟩
  · rw [at?_append_of_lt tr x (List.mem_range.mp hi)]; exact List.any_eq_false.mp h i hi
  · rw [at?_append_self_proj]
    cases hp : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option PQXDHEntry) with
    | none => rfl
    | some e => exact hlast e hp

theorem someEventB_append_non {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (x : E)
    (p : PQXDHEvent → Bool)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) : Option PQXDHEntry) = none)
    (h : (PQXDH.anyEventOnTrace PQXDH.PQXDHEvent) tr p = false) :
    (PQXDH.anyEventOnTrace PQXDH.PQXDHEvent) (tr.append x) p = false :=
  someEventB_append_of tr x p (fun _ hp => by rw [hnone] at hp; cases hp) h

theorem someEventB_append_false (tr : ExecTrace) (ev : PQXDHEvent)
    (p : PQXDHEvent → Bool) (hp : p ev = false)
    (h : (PQXDH.anyEventOnTrace PQXDH.PQXDHEvent) tr p = false) :
    (PQXDH.anyEventOnTrace PQXDH.PQXDHEvent) (tr.append (EvP ev)) p = false :=
  someEventB_append_of tr (EvP ev) p (fun _ h1 => by rw [proj_inj_eq] at h1; cases h1; exact hp) h

theorem someEventB_of_at? {tr : ExecTrace} {i : Nat} {ev : PQXDHEvent}
    {p : PQXDHEvent → Bool} (h : tr.at? i = some (EvP ev)) (hp : p ev = true) :
    (PQXDH.anyEventOnTrace PQXDH.PQXDHEvent) tr p = true := by
  have hi : i < tr.length := by
    have := Trace.at?_eq_some_implies_length_le (EntryT := PQXDHEntry) tr i
    rwa [h] at this
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?]
  exact List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, by rw [h]; exact hp⟩

theorem isCurrentSnapshot_append_self (tr : ExecTrace) (me : Participant) (st : TRState)
    {k : Nat} (hk : tr.length = k) :
    TripleRatchet.isCurrentSnapshot (tr.append (StT me st)) k = true := by
  subst hk
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?]
  rw [Trace.at?_append tr (StT me st), append_len, Nat.sub_self]; rfl

private theorem isCurrentSnapshot_append_of {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {k : Nat} {es : TRStEntry} (e : E)
    (hst : (tr.at? k : Option TRStEntry) = some es)
    (hlast : ∀ e' : TRStEntry,
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = some e' →
      ((e'.st.participant != es.st.participant) || (e'.st.state.initiator != es.st.state.initiator)) = true)
    (hcur : TripleRatchet.isCurrentSnapshot tr k = true) :
    TripleRatchet.isCurrentSnapshot (tr.append e) k = true := by
  have hk : k < tr.length := by
    have := Trace.at?_eq_some_implies_length_le (EntryT := TRStEntry) tr k
    rwa [hst] at this
  simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?] at hcur ⊢
  rw [hst] at hcur; rw [at?_mono (Trace.append_le tr e) hst]; dsimp only at hcur ⊢
  have hsub : (tr.append e).length - (k + 1) = (tr.length - (k + 1)) + 1 := by rw [append_len]; omega
  rw [hsub, List.range'_concat, show (k + 1) + 1 * (tr.length - (k + 1)) = tr.length by omega,
    List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun j hj => ?_, ?_⟩
  · rw [at?_append_of_lt tr e (by rw [List.mem_range'_1] at hj; omega)]
    exact List.all_eq_true.mp hcur j hj
  · rw [at?_append_self_proj]
    cases hp : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) with
    | none => rfl
    | some e' => exact hlast e' hp

theorem isCurrentSnapshot_append_non_st {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {k : Nat} (e : E)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none)
    (hcur : TripleRatchet.isCurrentSnapshot tr k = true) :
    TripleRatchet.isCurrentSnapshot (tr.append e) k = true := by
  cases hst : (tr.at? k : Option TRStEntry) with
  | none =>
    simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?, hst] at hcur
    cases hcur
  | some es =>
    exact isCurrentSnapshot_append_of e hst (fun _ hp => by rw [hnone] at hp; cases hp) hcur

theorem isCurrentSnapshot_append_st_ne {tr : ExecTrace} {me me' : Participant}
    {st st' : TRState} {k : Nat}
    (hst : tr.at? k = some (StT me st)) (hne : (me' != me) = true)
    (hcur : TripleRatchet.isCurrentSnapshot tr k = true) :
    TripleRatchet.isCurrentSnapshot (tr.append (StT me' st')) k = true :=
  isCurrentSnapshot_append_of (StT me' st') hst
    (fun _ hp => by rw [proj_inj_eq] at hp; cases hp; simp [hne]) hcur

@[dylean_trace_simps] theorem normalizeX25519Key_dhPk (sk : Bytes) :
    X25519.normalizeX25519Key (dhPk sk) = dhPk sk := by
  have hv : (dhPk sk).view? X25519.Variant.SubF = none :=
    DY.BytesView.view?_pack_eq_none X25519.Variant.SubF ({ sk := sk } : DiffieHellman.DhPk.SubF Bytes)
  unfold X25519.normalizeX25519Key; rw [hv]

@[dylean_trace_simps] theorem x25519LowOrder_dhPk (sk : Bytes) :
    TripleRatchet.x25519LowOrder (dhPk sk) = false := by
  have hv : (dhPk sk).view? X25519.Variant.SubF = none :=
    DY.BytesView.view?_pack_eq_none X25519.Variant.SubF ({ sk := sk } : DiffieHellman.DhPk.SubF Bytes)
  have hl0 : (dhPk sk).view? Literal.Literal.SubF = none :=
    DY.BytesView.view?_pack_eq_none Literal.Literal.SubF ({ sk := sk } : DiffieHellman.DhPk.SubF Bytes)
  have hl : Literal.bytesToLiteral (dhPk sk) = none := by
    dsimp only [Literal.bytesToLiteral, Literal.CanMkLiteral.bytesToLiteral]; rw [hl0]
  unfold TripleRatchet.x25519LowOrder X25519.normalizeX25519Key; rw [hv, hl]

@[dylean_trace_simps] theorem isCanonicalKey_dhPk (sk : Bytes) :
    PQXDH.isCanonicalKey (dhPk sk) = true := by
  have hv : (dhPk sk).view? X25519.Variant.SubF = none :=
    DY.BytesView.view?_pack_eq_none X25519.Variant.SubF ({ sk := sk } : DiffieHellman.DhPk.SubF Bytes)
  unfold PQXDH.isCanonicalKey; rw [hv, x25519LowOrder_dhPk sk]; rfl

@[dylean_trace_simps] theorem bytesToLiteral_spqrSendMsg (st coins : Bytes) :
    Literal.bytesToLiteral (Spqr.spqrSend st coins).2.2 = none := by
  have hl0 : ((Spqr.spqrSend st coins).2.2).view? Literal.Literal.SubF = none :=
    DY.BytesView.view?_pack_eq_none Literal.Literal.SubF ({ st := st, coins := coins } : Spqr.SendMsg.SubF Bytes)
  dsimp only [Literal.bytesToLiteral, Literal.CanMkLiteral.bytesToLiteral]; rw [hl0]

theorem spqrSend_st_not_init (st coins : Bytes) :
    (Spqr.spqrSend st coins).1.view? Spqr.InitState.SubF = none :=
  DY.BytesView.view?_pack_eq_none Spqr.InitState.SubF ({ st := st, coins := coins } : Spqr.SendState.SubF Bytes)

/-! ## 4. KDF Domain Separation -/

theorem concat_inj {a₁ b₁ a₂ b₂ : Bytes}
    (h : Concat.concat a₁ b₁ = Concat.concat a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hv := congrArg (fun x : Bytes => x.view? Concat.Concat.SubF) h
  simp only [Concat.concat, Concat.CanConcat.concat, BytesView.view_pack,
    Option.some.injEq, Concat.Concat.SubF.mk.injEq] at hv
  exact hv

theorem hmac_inj {k₁ m₁ k₂ m₂ : Bytes} (h : hmac k₁ m₁ = hmac k₂ m₂) :
    k₁ = k₂ ∧ m₁ = m₂ := by
  have hv := congrArg (fun b : Bytes => b.view? KdfExtract.KdfExtract.SubF) h
  dsimp only [hmac, KdfExtract.kdfExtract, KdfExtract.CanKdfExtract.kdfExtract] at hv
  rw [BytesView.view_pack, BytesView.view_pack] at hv
  injection hv with hv'; cases hv'; exact ⟨rfl, rfl⟩

theorem hkdfBlock1_inj {p₁ i₁ p₂ i₂ : Bytes}
    (h : hkdfBlock1 p₁ i₁ = hkdfBlock1 p₂ i₂) : p₁ = p₂ ∧ i₁ = i₂ := by
  obtain ⟨hp, hi⟩ := hmac_inj h; exact ⟨hp, (concat_inj hi).1⟩

theorem hkdfBlock2_inj {p₁ i₁ p₂ i₂ : Bytes}
    (h : hkdfBlock2 p₁ i₁ = hkdfBlock2 p₂ i₂) : p₁ = p₂ ∧ i₁ = i₂ := by
  obtain ⟨hp, hi⟩ := hmac_inj h; exact ⟨hp, (concat_inj (concat_inj hi).2).1⟩

theorem pqxdhLabel_ne_whisperRatchet : (pqxdhLabel : Bytes) ≠ lit "WhisperRatchet" := by
  intro h
  have hm := congrArg bytesToLiteral h
  simp only [pqxdhLabel, lit, bytesToLiteral_literalToBytes, Option.some.injEq,
    String.toUTF8_eq_toByteArray, String.toByteArray_inj] at hm
  have hl := congrArg String.toList hm; revert hl; decide

theorem pqxdhKdf_rk_ne_createChain_fst (ikm rk pk sk : Bytes) :
    (pqxdhKdf ikm).rk ≠ (createChain rk pk sk).1 :=
  fun h => pqxdhLabel_ne_whisperRatchet (hkdfBlock1_inj h).2

theorem pqxdhKdf_ck_ne_createChain_snd (ikm rk pk sk : Bytes) :
    (pqxdhKdf ikm).ck ≠ (createChain rk pk sk).2 :=
  fun h => pqxdhLabel_ne_whisperRatchet (hkdfBlock2_inj h).2

theorem pqxdhKdf_ck_ne_kdfCk_fst (ikm ck : Bytes) :
    (pqxdhKdf ikm).ck ≠ (kdfCk ck).1 := fun h =>
  DY.BytesView.pack_ne_pack_of_proj_none (hmac_inj h).2

/-! ## 5. Monadic `Preserves` / `PreservesWith` WP Combinators for `Composed.reachability` -/

@[expose] def Preserves (Inv : ExecTrace → Prop) {α : Type} (m : Traceful α) : Prop :=
  ∀ tr, Inv tr → Inv (m.run tr).2.val

@[expose] def PreservesWith (Inv : ExecTrace → Prop) {α : Type} (Post : α → Prop)
    (m : Traceful α) : Prop :=
  ∀ tr, Inv tr → Inv (m.run tr).2.val ∧ ∀ a, (m.run tr).1 = some a → Post a

theorem run_bind_fst {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).1 =
      match (x.run tr).1 with
      | some a => ((f a).run (x.run tr).2.val).1
      | none => none := by
  rw [Traceful.run_bind]; rcases x.run tr with ⟨_ | a, tr1⟩ <;> rfl

theorem run_bind_snd {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).2.val =
      match (x.run tr).1 with
      | some a => ((f a).run (x.run tr).2.val).2.val
      | none => (x.run tr).2.val := by
  rw [Traceful.run_bind]; rcases x.run tr with ⟨_ | a, tr1⟩ <;> rfl

theorem logEvent_fst {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    (ev : Ev) (tr : ExecTrace) :
    ((ProtocolEvent.logEvent ev).run tr).1 = some () := by
  rw [DY.ProtocolEvent.logEvent_eq_1, run_bind_fst, DY.appendEntry_eq_1,
    DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1]
  dsimp only; rw [Traceful.run_pure]

theorem logEvent_snd {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    (ev : Ev) (tr : ExecTrace) :
    ((ProtocolEvent.logEvent ev).run tr).2.val =
      tr.append ({ ev := ev } : ProtocolEvent.ExecEntryT Ev) := by
  rw [DY.ProtocolEvent.logEvent_eq_1, run_bind_snd, DY.appendEntry_eq_1,
    DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1]
  dsimp only; rw [Traceful.run_pure]

theorem logSkippedKeys_isSome (s : SessionInfo) (pk : Bytes) (rIdx src : Nat) :
    ∀ (ck : Bytes) (n : UInt32) (k : Nat) (tr : ExecTrace),
      ((logSkippedKeys s pk rIdx src ck n k).run tr).1.isSome = true
  | _, _, 0, _ => by unfold DY.Libsignal.TripleRatchet.logSkippedKeys; simp only [Traceful.run_pure]; rfl
  | ck, n, k + 1, tr => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys
    rw [run_bind_fst, logEvent_fst]
    exact logSkippedKeys_isSome s pk rIdx src (kdfCk ck).1 (n + 1) k _

theorem Preserves.of_id {Inv : ExecTrace → Prop} {α : Type} {x : Traceful α}
    (hx : ∀ tr, (x.run tr).2.val = tr) : Preserves Inv x := by
  intro tr h; rw [hx]; exact h

theorem Preserves.pure {Inv : ExecTrace → Prop} {α : Type} (a : α) :
    Preserves Inv (Pure.pure a : Traceful α) :=
  Preserves.of_id fun _ => by rw [DY.Traceful.run_eq_1]; rfl

theorem Preserves.failure {Inv : ExecTrace → Prop} {α : Type} :
    Preserves Inv (failure : Traceful α) :=
  Preserves.of_id fun _ => by rw [DY.Traceful.run_eq_1]; rfl

theorem Preserves.guardP {Inv : ExecTrace → Prop} (p : Prop) [Decidable p] :
    Preserves Inv (_root_.guard p : Traceful Unit) := by
  unfold _root_.guard; split
  · exact Preserves.pure _
  · exact Preserves.failure

theorem Preserves.requireTracePredicate {Inv : ExecTrace → Prop} (p : ExecTrace → Bool) :
    Preserves Inv (DY.Libsignal.PQXDH.guardTrace p) :=
  Preserves.of_id fun _ => by
    unfold DY.Libsignal.PQXDH.guardTrace; rw [DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1]

theorem Preserves.guardTrace {Inv : ExecTrace → Prop} (p : ExecTrace → Bool) :
    Preserves Inv (DY.Libsignal.TripleRatchet.guardTrace p) :=
  Preserves.of_id fun _ => by
    unfold DY.Libsignal.TripleRatchet.guardTrace; rw [DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1]

theorem Preserves.monadLiftErr {Inv : ExecTrace → Prop} {α : Type} (x : Err α) :
    Preserves Inv (monadLift x : Traceful α) :=
  Preserves.of_id fun _ => by
    cases (x : Option α) <;>
      (dsimp only [monadLift, MonadLift.monadLift]; rw [DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1])

theorem Preserves.traceLength {Inv : ExecTrace → Prop} :
    Preserves Inv traceLength :=
  Preserves.of_id fun _ => by
    unfold DY.Libsignal.TripleRatchet.traceLength; rw [DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1]

theorem Preserves.getEntry {Inv : ExecTrace → Prop} {E : Type} [ExecTraceTypes.Has E]
    (h : Nat) : Preserves Inv (DY.getEntry h : Traceful E) :=
  Preserves.of_id fun _ => by rw [DY.getEntry_eq_1, DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1]

theorem Preserves.bind {Inv : ExecTrace → Prop} {α β : Type}
    {x : Traceful α} {f : α → Traceful β}
    (hx : Preserves Inv x) (hf : ∀ a, Preserves Inv (f a)) : Preserves Inv (x >>= f) := by
  intro tr hInv; rw [Traceful.run_bind]; rcases h : x.run tr with ⟨o, trMid, _⟩
  have hMid : Inv trMid := by have := hx tr hInv; rw [h] at this; exact this
  cases o with
  | none => exact hMid
  | some a => exact hf a trMid hMid

theorem Preserves.bind_step {Inv₁ Inv₂ : ExecTrace → Prop} {α β : Type}
    {x : Traceful α} {f : α → Traceful β}
    (hx : ∀ tr, Inv₂ tr → (x.run tr).1.isSome = true ∧ Inv₂ (x.run tr).2.val)
    (hf : ∀ a tr, Inv₂ tr → Inv₁ ((f a).run tr).2.val) :
    ∀ tr, Inv₂ tr → Inv₁ ((x >>= f).run tr).2.val := by
  intro tr hInv; rw [Traceful.run_bind]; obtain ⟨hsome, hMid⟩ := hx tr hInv
  rcases h : x.run tr with ⟨_ | a, trMid, _⟩
  · rw [h] at hsome; cases hsome
  · rw [h] at hMid; exact hf a trMid hMid

theorem PreservesWith.of_preserves {Inv : ExecTrace → Prop} {α : Type} {x : Traceful α}
    (hx : Preserves Inv x) : PreservesWith Inv (fun _ => True) x :=
  fun tr hInv => ⟨hx tr hInv, fun _ _ => trivial⟩

theorem PreservesWith.pure {Inv : ExecTrace → Prop} {α : Type} {P : α → Prop}
    (a : α) (ha : P a) : PreservesWith Inv P (Pure.pure a : Traceful α) :=
  fun _ hInv => by rw [DY.Traceful.run_eq_1]; exact ⟨hInv, fun _ h => Option.some.inj h ▸ ha⟩

theorem PreservesWith.failure {Inv : ExecTrace → Prop} {α : Type} {P : α → Prop} :
    PreservesWith Inv P (failure : Traceful α) :=
  fun _ hInv => by rw [DY.Traceful.run_eq_1]; exact ⟨hInv, fun _ h => nomatch h⟩

theorem PreservesWith.bind {Inv : ExecTrace → Prop} {α β : Type}
    {P : α → Prop} {Q : β → Prop} {x : Traceful α} {f : α → Traceful β}
    (hx : PreservesWith Inv P x) (hf : ∀ a, P a → PreservesWith Inv Q (f a)) :
    PreservesWith Inv Q (x >>= f) := by
  intro tr hInv; rw [Traceful.run_bind]; obtain ⟨h1, h2⟩ := hx tr hInv
  rcases hrun : x.run tr with ⟨_ | a, trMid, _⟩
  · rw [hrun] at h1; exact ⟨h1, fun _ h => nomatch h⟩
  · rw [hrun] at h1; exact hf a (h2 a (congrArg Prod.fst hrun)) trMid h1

theorem PreservesWith.bind_preserves {Inv : ExecTrace → Prop} {α β : Type}
    {Q : β → Prop} {x : Traceful α} {f : α → Traceful β}
    (hx : Preserves Inv x) (hf : ∀ a, PreservesWith Inv Q (f a)) :
    PreservesWith Inv Q (x >>= f) :=
  PreservesWith.bind (PreservesWith.of_preserves hx) fun a _ => hf a

theorem PreservesWith.bind_guardP {Inv : ExecTrace → Prop} {β : Type}
    {Q : β → Prop} {p : Prop} {inst : Decidable p} {f : Unit → Traceful β}
    (hf : ∀ u : Unit, PreservesWith Inv Q (f u)) :
    PreservesWith Inv Q (@_root_.guard Traceful _ p inst >>= f) :=
  PreservesWith.bind_preserves (@Preserves.guardP Inv p inst) hf

theorem Preserves.bind_with {Inv : ExecTrace → Prop} {α β : Type}
    {P : α → Prop} {x : Traceful α} {f : α → Traceful β}
    (hx : PreservesWith Inv P x) (hf : ∀ a, P a → Preserves Inv (f a)) :
    Preserves Inv (x >>= f) := by
  intro tr hInv; rw [Traceful.run_bind]; obtain ⟨h1, h2⟩ := hx tr hInv
  rcases hrun : x.run tr with ⟨_ | a, trMid, _⟩
  · rw [hrun] at h1; exact h1
  · rw [hrun] at h1; exact hf a (h2 a (congrArg Prod.fst hrun)) trMid h1

theorem Preserves.genRand {Inv : ExecTrace → Prop}
    (hRnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n))) (n : Nat) :
    Preserves Inv (Random.genRand n) := fun tr h => by
  simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1,
    Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]
  exact hRnd tr n h

theorem Preserves.sendMessage {Inv : ExecTrace → Prop}
    (hNet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg))) (msg : Bytes) :
    Preserves Inv (Network.sendMessage msg) := fun tr h => by
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1]
  exact hNet tr msg h

private theorem Preserves.storeLocalState_gen {Inv : ExecTrace → Prop} {St : Type}
    [ExecTraceTypes.Has (PersistentLocalState.State.ExecEntryT St)]
    {p : Participant} {s : St}
    (hSt : ∀ tr, Inv tr → Inv (tr.append
      (PersistentGlobalState.State.ExecEntryT.mk
        ({ participant := p, state := s } : PersistentLocalState.LocalState St)))) :
    Preserves Inv (PersistentLocalState.storeLocalState p s) := fun tr h => by
  rw [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1]
  exact hSt tr h

theorem Preserves.storeLocalState_pq {Inv : ExecTrace → Prop} {p : Participant} {s : PQXDHState}
    (hSt : ∀ tr, Inv tr → Inv (tr.append (StP p s))) :
    Preserves Inv (PersistentLocalState.storeLocalState p s) := Preserves.storeLocalState_gen hSt

theorem Preserves.storeLocalState_tr {Inv : ExecTrace → Prop} {p : Participant} {s : TRState}
    (hSt : ∀ tr, Inv tr → Inv (tr.append (StT p s))) :
    Preserves Inv (PersistentLocalState.storeLocalState p s) := Preserves.storeLocalState_gen hSt

theorem Preserves.logEvent {Inv : ExecTrace → Prop} {Ev : Type}
    [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)] {ev : Ev}
    (hEv : ∀ tr, Inv tr → Inv (tr.append (⟨ev⟩ : ProtocolEvent.ExecEntryT Ev))) :
    Preserves Inv (ProtocolEvent.logEvent ev) := fun tr h => by
  rw [logEvent_snd]; exact hEv tr h

theorem Preserves.receiveMessage {Inv : ExecTrace → Prop} (h : Nat) :
    Preserves Inv (Network.receiveMessage h) := by
  simp only [DY.Network.receiveMessage_eq_1]
  exact Preserves.bind (Preserves.getEntry _) fun _ => Preserves.pure _

private theorem Preserves.getLocalState_gen {Inv : ExecTrace → Prop} {St : Type}
    [ExecTraceTypes.Has (PersistentLocalState.State.ExecEntryT St)]
    (p : Participant) (h : Nat) :
    Preserves Inv (PersistentLocalState.getLocalState p h : Traceful St) := by
  simp only [DY.PersistentLocalState.getLocalState_eq_1, DY.PersistentGlobalState.getGlobalState_eq_1]
  exact Preserves.bind (Preserves.bind (Preserves.getEntry _) fun _ => Preserves.pure _) fun _ =>
    Preserves.bind (Preserves.guardP _) fun _ => Preserves.pure _

theorem Preserves.getLocalState_tr {Inv : ExecTrace → Prop} (p : Participant) (h : Nat) :
    Preserves Inv (PersistentLocalState.getLocalState p h : Traceful TRState) :=
  Preserves.getLocalState_gen p h

theorem Preserves.getLocalState_pq {Inv : ExecTrace → Prop} (p : Participant) (h : Nat) :
    Preserves Inv (PersistentLocalState.getLocalState p h : Traceful PQXDHState) :=
  Preserves.getLocalState_gen p h

theorem getLocalState_tr_fst (me : Participant) (stH : Nat) (tr : ExecTrace) :
    ((PersistentLocalState.getLocalState me stH : Traceful TRState).run tr).1 =
      match (tr.at? stH : Option TRStEntry) with
      | some ⟨⟨p, st⟩⟩ => if p = me then some st else none
      | none => none := by
  rw [DY.PersistentLocalState.getLocalState_eq_1, DY.PersistentGlobalState.getGlobalState_eq_1,
    run_bind_fst, run_bind_fst, run_bind_snd, DY.getEntry_eq_1, DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1]
  rcases (tr.at? stH : Option TRStEntry) with _ | ⟨⟨p, st⟩⟩
  · rfl
  · dsimp only; rw [DY.Traceful.run_eq_1]
    change (((if p = me then pure () else failure : Traceful Unit) >>= fun _ => pure st).run tr).1 =
      if p = me then some st else none
    by_cases hp : p = me <;> simp only [hp, ↓reduceIte, run_bind_fst, Traceful.run_pure, Traceful.run_failure]

theorem getLocalState_tr_snd (me : Participant) (stH : Nat) (tr : ExecTrace) :
    ((PersistentLocalState.getLocalState me stH : Traceful TRState).run tr).2.val = tr :=
  Preserves.getLocalState_tr (Inv := fun t => t = tr) me stH tr rfl

theorem Preserves.receiveSignalMsg {Inv : ExecTrace → Prop} (msgH : Nat) :
    Preserves Inv (receiveSignalMsg msgH) := by
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg
  refine Preserves.bind (Preserves.receiveMessage _) fun _ => ?_
  split
  · exact Preserves.bind (Preserves.guardP _) fun _ => Preserves.pure _
  · exact Preserves.failure

theorem Preserves.verifyMacAndDecrypt {Inv : ExecTrace → Prop}
    (st : TRState) (msg : TRSignalMsg) (pqSalt seed : Bytes) :
    Preserves Inv (verifyMacAndDecrypt st msg pqSalt seed) := by
  unfold DY.Libsignal.TripleRatchet.verifyMacAndDecrypt
  exact Preserves.bind (Preserves.guardP _) fun _ => Preserves.monadLiftErr _

theorem Preserves.getKey {Inv : ExecTrace → Prop} (p : Participant) (stateIdx : Nat)
    (kind : KeyKind) : Preserves Inv (getKey p stateIdx kind) := by
  unfold DY.Libsignal.PQXDH.getKey
  exact Preserves.bind (Preserves.getLocalState_pq p stateIdx) fun _ =>
    Preserves.bind (Preserves.guardP _) fun _ => Preserves.pure _

theorem Preserves.lookupIdentity {Inv : ExecTrace → Prop} (p : Participant)
    (regIdx : Nat) : Preserves Inv (lookupIdentity p regIdx) := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  refine Preserves.bind (Preserves.getEntry _) fun e => ?_
  rcases e with ⟨ev⟩
  cases ev <;> try exact Preserves.failure
  exact Preserves.bind (Preserves.guardP _) fun _ => Preserves.pure _

theorem bobAgreement_eq_pqxdhKdf {ikB spkSk pqsk : Bytes} {opkSk : Option Bytes}
    {ikA ek ct : Bytes} {keys : HandshakeKeys}
    (h : bobAgreement ikB spkSk pqsk opkSk ikA ek ct = some keys) :
    ∃ ikm, keys = pqxdhKdf ikm := by
  unfold DY.Libsignal.PQXDH.bobAgreement at h
  change some (pqxdhKdf _) = some keys at h
  injection h with h; exact ⟨_, h.symm⟩

theorem preservesWith_aliceHandshake {Inv : ExecTrace → Prop}
    (hRnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles) :
    PreservesWith Inv (fun o : AliceHandshakeOut => ∃ ikm, o.keys = pqxdhKdf ikm)
      (aliceHandshake a b idStateIdx regIdxB bh) := by
  unfold DY.Libsignal.PQXDH.aliceHandshake
  refine PreservesWith.bind_preserves (Preserves.getKey _ _ _) fun _ =>
    PreservesWith.bind_preserves (Preserves.lookupIdentity _ _) fun ⟨_, _⟩ =>
    PreservesWith.bind_preserves (Preserves.receiveMessage _) fun _ =>
    PreservesWith.bind_preserves (Preserves.receiveMessage _) fun _ =>
    PreservesWith.bind_preserves (Preserves.receiveMessage _) fun _ =>
    PreservesWith.bind_preserves (Preserves.receiveMessage _) fun _ =>
    PreservesWith.bind_preserves (Preserves.guardP _) fun _ =>
    PreservesWith.bind_preserves (Preserves.guardP _) fun _ => ?_
  cases bh.opk <;>
    (try refine PreservesWith.bind_preserves (Preserves.receiveMessage _) fun _ => ?_) <;>
    exact PreservesWith.bind_preserves (Preserves.pure _) fun _ =>
      PreservesWith.bind_preserves (Preserves.genRand hRnd 32) fun _ =>
      PreservesWith.bind_preserves (Preserves.guardP _) fun _ =>
      PreservesWith.bind_preserves (Preserves.guardP _) fun _ =>
      PreservesWith.bind_preserves (Preserves.genRand hRnd 32) fun _ =>
      PreservesWith.pure _ ⟨_, rfl⟩

theorem preservesWith_bobHandshake {Inv : ExecTrace → Prop}
    (b a : Participant) (kh : BobKeyHandles) (regIdxA ekIdx ctIdx : Nat) :
    PreservesWith Inv (fun o : BobHandshakeOut => ∃ ikm, o.keys = pqxdhKdf ikm)
      (bobHandshake b a kh regIdxA ekIdx ctIdx) := by
  unfold DY.Libsignal.PQXDH.bobHandshake
  refine PreservesWith.bind_preserves (Preserves.getKey _ _ _) fun _ =>
    PreservesWith.bind_preserves (Preserves.getKey _ _ _) fun _ =>
    PreservesWith.bind_preserves (Preserves.getKey _ _ _) fun _ => ?_
  cases kh.opk <;>
    (try refine PreservesWith.bind_preserves (Preserves.getKey _ _ _) fun _ => ?_) <;>
    (refine PreservesWith.bind_preserves (Preserves.pure _) fun _ =>
      PreservesWith.bind_preserves (Preserves.lookupIdentity _ _) fun ⟨_, _⟩ =>
      PreservesWith.bind_preserves (Preserves.receiveMessage _) fun _ =>
      PreservesWith.bind_preserves (Preserves.receiveMessage _) fun _ =>
      PreservesWith.bind_preserves (Preserves.guardP _) fun _ => ?_;
     split
     · next hagree => exact PreservesWith.pure _ (bobAgreement_eq_pqxdhKdf hagree)
     · exact PreservesWith.failure)

/-! ## 6. Generic Step Preservation Lemmas for Standard `Composed` Transitions -/

abbrev NonDonePQX (ev : PQXDHEvent) : Prop :=
  ∀ a b ikA ikB spk pqpk opk ek ct keys,
    ev ≠ PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys ∧
    ev ≠ PQXDHEvent.BobDone a b ikA ikB spk pqpk opk ek ct keys

local macro "non_done_pqx" : term =>
  `(fun _ _ _ _ _ _ _ _ _ _ => And.intro (fun h => nomatch h) (fun h => nomatch h))

local macro "cpstep" : tactic => `(tactic| repeat first
  | exact Preserves.pure _
  | exact Preserves.failure
  | exact non_done_pqx
  | apply_assumption
  | refine Preserves.bind (Preserves.requireTracePredicate _) fun _ => ?_
  | refine Preserves.bind (Preserves.guardTrace _) fun _ => ?_
  | refine Preserves.bind (Preserves.receiveMessage _) fun _ => ?_
  | refine Preserves.bind (Preserves.getKey _ _ _) fun _ => ?_
  | refine Preserves.bind (Preserves.getLocalState_tr _ _) fun _ => ?_
  | refine Preserves.bind (Preserves.monadLiftErr _) fun _ => ?_
  | (refine Preserves.bind ?_ fun _ => ?_; first | (apply_assumption; try exact non_done_pqx)))

theorem preserves_registerIdentity {Inv : ExecTrace → Prop}
    (hRnd : ∀ n, Preserves Inv (Random.genRand n))
    (hNet : ∀ m, Preserves Inv (Network.sendMessage m))
    (hPQX : ∀ ev : PQXDHEvent, NonDonePQX ev → Preserves Inv (ProtocolEvent.logEvent ev))
    (hStPQ : ∀ p s, Preserves Inv (PersistentLocalState.storeLocalState p (s : PQXDHState)))
    (p : Participant) : Preserves Inv (registerIdentity p) := by
  unfold DY.Libsignal.PQXDH.registerIdentity; cpstep

theorem preserves_registerCorruptIdentity {Inv : ExecTrace → Prop}
    (hPQX : ∀ ev : PQXDHEvent, NonDonePQX ev → Preserves Inv (ProtocolEvent.logEvent ev))
    (p : Participant) (skIdx : Nat) : Preserves Inv (registerCorruptIdentity p skIdx) := by
  unfold DY.Libsignal.PQXDH.registerCorruptIdentity; cpstep

theorem preserves_genSignedPrekey {Inv : ExecTrace → Prop}
    (hRnd : ∀ n, Preserves Inv (Random.genRand n))
    (hNet : ∀ m, Preserves Inv (Network.sendMessage m))
    (hPQX : ∀ ev : PQXDHEvent, NonDonePQX ev → Preserves Inv (ProtocolEvent.logEvent ev))
    (hStPQ : ∀ p s, Preserves Inv (PersistentLocalState.storeLocalState p (s : PQXDHState)))
    (b : Participant) (idStateIdx : Nat) : Preserves Inv (genSignedPrekey b idStateIdx) := by
  unfold DY.Libsignal.PQXDH.genSignedPrekey; cpstep

theorem preserves_genPQPrekey {Inv : ExecTrace → Prop}
    (hRnd : ∀ n, Preserves Inv (Random.genRand n))
    (hNet : ∀ m, Preserves Inv (Network.sendMessage m))
    (hPQX : ∀ ev : PQXDHEvent, NonDonePQX ev → Preserves Inv (ProtocolEvent.logEvent ev))
    (hStPQ : ∀ p s, Preserves Inv (PersistentLocalState.storeLocalState p (s : PQXDHState)))
    (b : Participant) (idStateIdx : Nat) : Preserves Inv (genPQPrekey b idStateIdx) := by
  unfold DY.Libsignal.PQXDH.genPQPrekey; cpstep

theorem preserves_genOneTimePrekey {Inv : ExecTrace → Prop}
    (hRnd : ∀ n, Preserves Inv (Random.genRand n))
    (hNet : ∀ m, Preserves Inv (Network.sendMessage m))
    (hPQX : ∀ ev : PQXDHEvent, NonDonePQX ev → Preserves Inv (ProtocolEvent.logEvent ev))
    (hStPQ : ∀ p s, Preserves Inv (PersistentLocalState.storeLocalState p (s : PQXDHState)))
    (b : Participant) : Preserves Inv (genOneTimePrekey b) := by
  unfold DY.Libsignal.PQXDH.genOneTimePrekey; cpstep

theorem preserves_messageEncryptAbort {Inv : ExecTrace → Prop}
    (hRnd : ∀ n, Preserves Inv (Random.genRand n))
    (me : Participant) (stH : Nat) : Preserves Inv (messageEncryptAbort me stH) := by
  unfold DY.Libsignal.TripleRatchet.messageEncryptAbort; cpstep

theorem preserves_exposeSpqr {Inv : ExecTrace → Prop}
    (hNet : ∀ m, Preserves Inv (Network.sendMessage m))
    (hSpqr : ∀ s sp r, Preserves Inv (ProtocolEvent.logEvent (TREvent.ExposedSpqr s sp r)))
    (me : Participant) (stH : Nat) : Preserves Inv (exposeSpqr me stH) := by
  unfold DY.Libsignal.TripleRatchet.exposeSpqr; cpstep

theorem preserves_exposeSkipped {Inv : ExecTrace → Prop}
    (hNet : ∀ m, Preserves Inv (Network.sendMessage m))
    (hMk : ∀ s seed n rIdx, Preserves Inv (ProtocolEvent.logEvent (TREvent.ExposedMK s seed n rIdx)))
    (evH : Nat) : Preserves Inv (exposeSkipped evH) := by
  unfold DY.Libsignal.TripleRatchet.exposeSkipped
  refine Preserves.bind (Preserves.getEntry evH) fun ⟨ev⟩ => ?_
  cases ev <;> cpstep

theorem preserves_compromiseIK {Inv : ExecTrace → Prop}
    (hNet : ∀ m, Preserves Inv (Network.sendMessage m))
    (hPQX : ∀ ev : PQXDHEvent, NonDonePQX ev → Preserves Inv (ProtocolEvent.logEvent ev))
    (p : Participant) (stateIdx : Nat) : Preserves Inv (compromiseIK p stateIdx) := by
  unfold DY.Libsignal.PQXDH.compromiseIK; cpstep

theorem preserves_compromiseSPK {Inv : ExecTrace → Prop}
    (hNet : ∀ m, Preserves Inv (Network.sendMessage m))
    (hPQX : ∀ ev : PQXDHEvent, NonDonePQX ev → Preserves Inv (ProtocolEvent.logEvent ev))
    (b : Participant) (stateIdx : Nat) : Preserves Inv (compromiseSPK b stateIdx) := by
  unfold DY.Libsignal.PQXDH.compromiseSPK; cpstep

theorem preserves_compromisePQSPK {Inv : ExecTrace → Prop}
    (hNet : ∀ m, Preserves Inv (Network.sendMessage m))
    (hPQX : ∀ ev : PQXDHEvent, NonDonePQX ev → Preserves Inv (ProtocolEvent.logEvent ev))
    (b : Participant) (stateIdx : Nat) : Preserves Inv (compromisePQSPK b stateIdx) := by
  unfold DY.Libsignal.PQXDH.compromisePQSPK; cpstep

theorem preserves_compromiseOPK {Inv : ExecTrace → Prop}
    (hNet : ∀ m, Preserves Inv (Network.sendMessage m))
    (hPQX : ∀ ev : PQXDHEvent, NonDonePQX ev → Preserves Inv (ProtocolEvent.logEvent ev))
    (b : Participant) (stateIdx : Nat) : Preserves Inv (compromiseOPK b stateIdx) := by
  unfold DY.Libsignal.PQXDH.compromiseOPK; cpstep

theorem preserves_invertDH {Inv : ExecTrace → Prop}
    (hNet : ∀ m, Preserves Inv (Network.sendMessage m))
    (pkIdx : Nat) : Preserves Inv (invertDH pkIdx) := by
  unfold DY.Libsignal.PQXDH.invertDH; cpstep; split <;> cpstep

theorem preserves_invertKEM {Inv : ExecTrace → Prop}
    (hNet : ∀ m, Preserves Inv (Network.sendMessage m))
    (pkIdx : Nat) : Preserves Inv (invertKEM pkIdx) := by
  unfold DY.Libsignal.PQXDH.invertKEM; cpstep

/-- Reachability induction step dispatcher across all 23 transitions of `Composed.reachability`. -/
theorem Preserves.composed_step {Inv : ExecTrace → Prop}
    (hNet : ∀ (msg : Bytes) (tr : ExecTrace),
      msg.AttackerKnows tr → Inv tr → Inv (tr.append (NetE msg)))
    (hRegId : ∀ p, Preserves Inv (registerIdentity p))
    (hRegCorrupt : ∀ p skIdx, Preserves Inv (registerCorruptIdentity p skIdx))
    (hGenSpk : ∀ b idStateIdx, Preserves Inv (genSignedPrekey b idStateIdx))
    (hGenPq : ∀ b idStateIdx, Preserves Inv (genPQPrekey b idStateIdx))
    (hGenOpk : ∀ b, Preserves Inv (genOneTimePrekey b))
    (hAliceStart : ∀ a b idStateIdx regIdxB bh, Preserves Inv (aliceStart a b idStateIdx regIdxB bh))
    (hBobStart : ∀ b a kh regIdxA mh pqIdx spqrMsgIdx,
      Preserves Inv (bobStart b a kh regIdxA mh pqIdx spqrMsgIdx))
    (hMsgEnc : ∀ me stH coinsLen pqIdx, Preserves Inv (messageEncrypt me stH coinsLen pqIdx))
    (hMsgEncAbort : ∀ me stH, Preserves Inv (messageEncryptAbort me stH))
    (hMsgDec : ∀ me stH msgH pqIdx spqrMsgIdx,
      Preserves Inv (messageDecrypt me stH msgH pqIdx spqrMsgIdx))
    (hMsgDecSkip : ∀ me stH msgH evH pqIdx spqrMsgIdx,
      Preserves Inv (messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx))
    (hExpKey : ∀ me stH k, Preserves Inv (exposeKey me stH k))
    (hExpSpqr : ∀ me stH, Preserves Inv (exposeSpqr me stH))
    (hExpSkip : ∀ evH, Preserves Inv (exposeSkipped evH))
    (hCompIk : ∀ p stateIdx, Preserves Inv (compromiseIK p stateIdx))
    (hCompSpk : ∀ b stateIdx, Preserves Inv (compromiseSPK b stateIdx))
    (hCompPq : ∀ b stateIdx, Preserves Inv (compromisePQSPK b stateIdx))
    (hCompOpk : ∀ b stateIdx, Preserves Inv (compromiseOPK b stateIdx))
    (hBreakDh : Preserves Inv breakDH)
    (hBreakKem : Preserves Inv breakKEM)
    (hInvDh : ∀ msgIdx, Preserves Inv (invertDH msgIdx))
    (hInvKem : ∀ msgIdx, Preserves Inv (invertKEM msgIdx))
    (input : reachability.Input) (tr : ExecTrace)
    (hPre : reachability.PreCond input tr) (hInv : Inv tr) :
    Inv (((reachability.step input).snd).run tr).2.val := by
  rcases input with ⟨⟨i, hi⟩, inp⟩
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · let msg : Bytes := inp
    change Inv ((Network.sendMessage msg).run tr).2.val
    rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1]
    exact hNet msg tr hPre hInv
  · exact hRegId inp tr hInv
  · rcases inp with ⟨p, skIdx⟩; exact hRegCorrupt p skIdx tr hInv
  · rcases inp with ⟨b, idStateIdx⟩; exact hGenSpk b idStateIdx tr hInv
  · rcases inp with ⟨b, idStateIdx⟩; exact hGenPq b idStateIdx tr hInv
  · exact hGenOpk inp tr hInv
  · rcases inp with ⟨a, b, idStateIdx, regIdxB, bh⟩; exact hAliceStart a b idStateIdx regIdxB bh tr hInv
  · rcases inp with ⟨b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx⟩
    exact hBobStart b a kh regIdxA mh pqIdx spqrMsgIdx tr hInv
  · rcases inp with ⟨me, stH, coinsLen, pqIdx⟩; exact hMsgEnc me stH coinsLen pqIdx tr hInv
  · rcases inp with ⟨me, stH⟩; exact hMsgEncAbort me stH tr hInv
  · rcases inp with ⟨me, stH, msgH, pqIdx, spqrMsgIdx⟩
    exact hMsgDec me stH msgH pqIdx spqrMsgIdx tr hInv
  · rcases inp with ⟨me, stH, msgH, evH, pqIdx, spqrMsgIdx⟩
    exact hMsgDecSkip me stH msgH evH pqIdx spqrMsgIdx tr hInv
  · rcases inp with ⟨me, stH, k⟩; exact hExpKey me stH k tr hInv
  · rcases inp with ⟨me, stH⟩; exact hExpSpqr me stH tr hInv
  · exact hExpSkip inp tr hInv
  · rcases inp with ⟨p, stateIdx⟩; exact hCompIk p stateIdx tr hInv
  · rcases inp with ⟨b, stateIdx⟩; exact hCompSpk b stateIdx tr hInv
  · rcases inp with ⟨b, stateIdx⟩; exact hCompPq b stateIdx tr hInv
  · rcases inp with ⟨b, stateIdx⟩; exact hCompOpk b stateIdx tr hInv
  · exact hBreakDh tr hInv
  · exact hBreakKem tr hInv
  · exact hInvDh inp tr hInv
  · exact hInvKem inp tr hInv
  · omega

/-- One-shot reachability induction when the 15 standard non-ratchet transitions follow directly
from basic append rules (`hRnd`, `hNet`, `hPQX`, `hStPQ`, `hSpqr`, `hMk`). -/
theorem reachable_ind_standard {Inv : ExecTrace → Prop}
    (hNil : Inv Trace.nil)
    (hRnd : ∀ n, Preserves Inv (Random.genRand n))
    (hNet : ∀ m, Preserves Inv (Network.sendMessage m))
    (hPQX : ∀ ev : PQXDHEvent, NonDonePQX ev → Preserves Inv (ProtocolEvent.logEvent ev))
    (hStPQ : ∀ p s, Preserves Inv (PersistentLocalState.storeLocalState p (s : PQXDHState)))
    (hSpqr : ∀ s sp r, Preserves Inv (ProtocolEvent.logEvent (TREvent.ExposedSpqr s sp r)))
    (hMk : ∀ s seed n rIdx, Preserves Inv (ProtocolEvent.logEvent (TREvent.ExposedMK s seed n rIdx)))
    (hAliceStart : ∀ a b idStateIdx regIdxB bh, Preserves Inv (aliceStart a b idStateIdx regIdxB bh))
    (hBobStart : ∀ b a kh regIdxA mh pqIdx spqrMsgIdx,
      Preserves Inv (bobStart b a kh regIdxA mh pqIdx spqrMsgIdx))
    (hMsgEnc : ∀ me stH coinsLen pqIdx, Preserves Inv (messageEncrypt me stH coinsLen pqIdx))
    (hMsgDec : ∀ me stH msgH pqIdx spqrMsgIdx,
      Preserves Inv (messageDecrypt me stH msgH pqIdx spqrMsgIdx))
    (hMsgDecSkip : ∀ me stH msgH evH pqIdx spqrMsgIdx,
      Preserves Inv (messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx))
    (hExpKey : ∀ me stH k, Preserves Inv (exposeKey me stH k))
    {tr : ExecTrace} (hReach : tr.Reachable reachability) : Inv tr := by
  induction hReach with
  | Base => exact hNil
  | Step input hPre _ ih =>
    exact Preserves.composed_step
      (fun msg tr _ h => by
        have := hNet msg tr h
        rwa [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1] at this)
      (preserves_registerIdentity hRnd hNet hPQX hStPQ)
      (preserves_registerCorruptIdentity hPQX)
      (preserves_genSignedPrekey hRnd hNet hPQX hStPQ)
      (preserves_genPQPrekey hRnd hNet hPQX hStPQ)
      (preserves_genOneTimePrekey hRnd hNet hPQX hStPQ)
      hAliceStart hBobStart hMsgEnc
      (preserves_messageEncryptAbort hRnd)
      hMsgDec hMsgDecSkip hExpKey
      (preserves_exposeSpqr hNet hSpqr)
      (preserves_exposeSkipped hNet hMk)
      (preserves_compromiseIK hNet hPQX)
      (preserves_compromiseSPK hNet hPQX)
      (preserves_compromisePQSPK hNet hPQX)
      (preserves_compromiseOPK hNet hPQX)
      (hPQX _ non_done_pqx) (hPQX _ non_done_pqx)
      (preserves_invertDH hNet)
      (preserves_invertKEM hNet)
      input _ hPre ih

/-! ## 7. Polymorphic Event-Index Filter and Trace-Witness Tactics -/

abbrev evIdxOf (Ev : Type) [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    (tr : ExecTrace) (p : Ev → Bool) : List Nat :=
  (List.range tr.length).filter fun i =>
    match tr.getEventAt Ev i with
    | some e => p e
    | none => false

theorem mem_evIdxOf {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {p : Ev → Bool} {e : Ev} {i : Nat}
    (h : tr.EventLoggedAt e i) (hp : p e = true) : i ∈ evIdxOf Ev tr p := by
  have hl := Trace.EventLoggedAt_implies_i_le_length e i tr h
  rw [Trace.EventLoggedAt_eq_getEventAt] at h
  simp only [evIdxOf, List.mem_filter, List.mem_range, h, hp, and_self, hl]

theorem not_logged_of_evIdxOf {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {p : Ev → Bool} (hidx : evIdxOf Ev tr p = [])
    {e : Ev} (hp : p e = true) : ¬ tr.EventLogged e := by
  rintro ⟨i, hi⟩
  have hmem := mem_evIdxOf hi hp
  rw [hidx] at hmem; exact List.not_mem_nil hmem

theorem evIdxOf_nil (Ev : Type) [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    (p : Ev → Bool) : evIdxOf Ev Trace.nil p = [] := by
  unfold evIdxOf; rw [nil_len]; rfl

theorem evIdxOf_append_non {Ev E : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    [ExecTraceTypes.Has E] (tr : ExecTrace) (x : E) (p : Ev → Bool)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) :
      Option (ProtocolEvent.ExecEntryT Ev)) = none) :
    evIdxOf Ev (tr.append x) p = evIdxOf Ev tr p := by
  unfold evIdxOf
  rw [append_len, List.range_succ, List.filter_append,
    List.filter_cons_of_neg (by simp only [DY.Trace.getEventAt_eq_1, at?_append_self_proj, hnone]; decide),
    List.filter_nil, List.append_nil]
  exact List.filter_congr fun i hi => by
    simp only [DY.Trace.getEventAt_eq_1, at?_append_of_lt tr x (List.mem_range.mp hi)]

theorem evIdxOf_append_ev {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    (tr : ExecTrace) (ev : Ev) (p : Ev → Bool) :
    evIdxOf Ev (tr.append (⟨ev⟩ : ProtocolEvent.ExecEntryT Ev)) p =
      cond (p ev) (evIdxOf Ev tr p ++ [tr.length]) (evIdxOf Ev tr p) := by
  unfold evIdxOf; rw [append_len, List.range_succ, List.filter_append]
  cases hp : p ev
  · rw [List.filter_cons_of_neg (by simp only [DY.Trace.getEventAt_eq_1, Trace.at?_append, hp]; decide),
      List.filter_nil, List.append_nil]
    exact List.filter_congr fun i hi => by
      simp only [DY.Trace.getEventAt_eq_1, at?_append_of_lt tr _ (List.mem_range.mp hi)]
  · rw [List.filter_cons_of_pos (by simp only [DY.Trace.getEventAt_eq_1, Trace.at?_append, hp]),
      List.filter_nil]
    exact congrArg (· ++ [tr.length]) (List.filter_congr fun i hi => by
      simp only [DY.Trace.getEventAt_eq_1, at?_append_of_lt tr _ (List.mem_range.mp hi)])

theorem evIdxOf_append_ev_false {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    (tr : ExecTrace) (ev : Ev) (p : Ev → Bool) (hp : p ev = false) :
    evIdxOf Ev (tr.append (⟨ev⟩ : ProtocolEvent.ExecEntryT Ev)) p = evIdxOf Ev tr p := by
  rw [evIdxOf_append_ev, hp]; rfl

theorem evIdxOf_eq_nil_of_le {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {t1 t2 : ExecTrace} {p : Ev → Bool} (hle : t1 ≤ t2) (h2 : evIdxOf Ev t2 p = []) :
    evIdxOf Ev t1 p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr; intro i hi
  simp only [evIdxOf, List.mem_filter, List.mem_range, DY.Trace.getEventAt_eq_1] at hi
  cases hat : (t1.at? i : Option (ProtocolEvent.ExecEntryT Ev)) with
  | none => rw [hat] at hi; exact Bool.noConfusion hi.2
  | some ev =>
    rw [hat] at hi
    have hmem : i ∈ evIdxOf Ev t2 p := mem_evIdxOf (eventLoggedAt_of_at? (at?_mono hle hat)) hi.2
    rw [h2] at hmem; exact List.not_mem_nil hmem

theorem someEventB_of_evIdxOf_nil {tr : ExecTrace} {p : PQXDHEvent → Bool}
    (h : evIdxOf PQXDHEvent tr p = []) :
    (PQXDH.anyEventOnTrace PQXDH.PQXDHEvent) tr p = false := by
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, List.any_eq_false]
  intro i hi
  cases hat : (tr.at? i : Option PQXDHEntry) with
  | none => dsimp only; exact Bool.false_ne_true
  | some ev =>
    dsimp only; cases hp : p ev.ev
    · exact Bool.false_ne_true
    · intro _; have hmem := mem_evIdxOf (eventLoggedAt_of_at? hat) hp
      rw [h] at hmem; exact List.not_mem_nil hmem

/-- Peel trailing `Trace.append` steps to close `t1 ≤ ((t1.append _).append _) ...`. -/
macro "dy_le" : tactic =>
  `(tactic| repeat (first
    | exact DY.Trace.le_refl _
    | exact DY.Trace.append_le _ _
    | assumption
    | refine Symbolic.Proofs.DyWP.ComposedWP.le_append_of_le ?_ _))

/-- Peel trailing `Trace.append` steps to close `(... (tr.append e) ...).at? i = some e`. -/
macro "dy_at" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    repeat (first
      | exact Symbolic.Proofs.DyWP.ComposedWP.at?_append_at _ _ (by simp only [dylean_trace_simps, $args,*]; try omega)
      | refine Symbolic.Proofs.DyWP.ComposedWP.at?_mono (DY.Trace.append_le _ _) ?_)))

/-- Peel trailing `isCurrentSnapshot_append_non_st` steps until `h` closes the goal. -/
macro "dy_cur_non_st" h:ident : tactic =>
  `(tactic| repeat (first | exact $h | refine Symbolic.Proofs.DyWP.ComposedWP.isCurrentSnapshot_append_non_st _ rfl ?_))

/-- Peel trailing `evIdxOf_append_non` and false `evIdxOf_append_ev_false` steps. -/
macro "dy_ev_peel" : tactic =>
  `(tactic| repeat (first
    | rw [Symbolic.Proofs.DyWP.ComposedWP.evIdxOf_append_non _ _ _ rfl]
    | rw [Symbolic.Proofs.DyWP.ComposedWP.evIdxOf_append_ev_false _ _ _ rfl]))

/-! ## 8. Generic 12-Theory `AttackerKnowledge` Closure & `BaseAttackerKnows` Append Rules -/

/-- Closure obligations for all 12 composed attacker-knowledge theories, optionally carrying an
ambient closed predicate `R` (e.g. `fun _ => True` for trace-independent `Pub` closures or
`(·.AttackerKnows tr)` for trace-indexed inductions). -/
structure AttackerClosureOpsOn (R Q : Bytes → Prop) : Prop where
  lit : ∀ bs, R (Literal.literalToBytes bs) → Q (Literal.literalToBytes bs)
  concat : ∀ l r, R (Concat.concat l r) → R l → R r → Q l → Q r → Q (Concat.concat l r)
  splitLeft : ∀ l r, R l → R (Concat.concat l r) → Q (Concat.concat l r) → Q l
  splitRight : ∀ l r, R r → R (Concat.concat l r) → Q (Concat.concat l r) → Q r
  dhPk : ∀ sk, R (DiffieHellman.dhPk sk) → R sk → Q sk → Q (DiffieHellman.dhPk sk)
  dh : ∀ pk sk, R (DiffieHellman.dh pk sk) → R pk → R sk → Q pk → Q sk → Q (DiffieHellman.dh pk sk)
  kdf : ∀ s m, R (KdfExtract.kdfExtract s m) → R s → R m → Q s → Q m → Q (KdfExtract.kdfExtract s m)
  symEnc : ∀ k iv m, R (SymEnc.symEnc k iv m) → R k → R iv → R m → Q k → Q iv → Q m →
    Q (SymEnc.symEnc k iv m)
  symDec : ∀ k iv ct m, SymEnc.symDec k iv ct = some m → R m → R k → R iv → R ct →
    Q k → Q iv → Q ct → Q m
  trunc : ∀ m, R (Trunc.trunc8 m) → R m → Q m → Q (Trunc.trunc8 m)
  x25519Var : ∀ key (v : Fin 4) (t : Fin 8), R (X25519.x25519TorsionVariant key v t) →
    R key → Q key → Q (X25519.x25519TorsionVariant key v t)
  x25519Unvar : ∀ x : X25519.Variant.SubF Bytes, R x.key → R x.pack → Q x.pack → Q x.key
  kemPk : ∀ sk, R (PQKem.kemPk sk) → R sk → Q sk → Q (PQKem.kemPk sk)
  kemEncapFst : ∀ pk e, R (PQKem.kemEncap pk e).1 → R pk → R e → Q pk → Q e → Q (PQKem.kemEncap pk e).1
  kemEncapSnd : ∀ pk e, R (PQKem.kemEncap pk e).2 → R pk → R e → Q pk → Q e → Q (PQKem.kemEncap pk e).2
  kemDecap : ∀ sk ct ss, PQKem.kemDecap sk ct = some ss → R ss → R sk → R ct → Q sk → Q ct → Q ss
  kemRej : ∀ sk ct, R (({ sk := sk, cipher := ct } : PQKem.RejKey.SubF Bytes).pack) →
    R sk → R ct → Q sk → Q ct → Q (({ sk := sk, cipher := ct } : PQKem.RejKey.SubF Bytes).pack)
  vk : ∀ sk, R (Signature.vk sk) → R sk → Q sk → Q (Signature.vk sk)
  sign : ∀ sk n m, R (Signature.sign sk n m) → R sk → R n → R m → Q sk → Q n → Q m →
    Q (Signature.sign sk n m)
  spqrInit : ∀ a p, R (Spqr.spqrInit a p) → R a → R p → Q a → Q p → Q (Spqr.spqrInit a p)
  spqrChainKey : ∀ a p idx, R (Spqr.spqrChainKey a p idx) → R a → R p → R idx →
    Q a → Q p → Q idx → Q (Spqr.spqrChainKey a p idx)
  spqrSendState : ∀ st c, R (Spqr.spqrSend st c).1 → R st → R c → Q st → Q c → Q (Spqr.spqrSend st c).1
  spqrSendKey : ∀ st c, R (Spqr.spqrSend st c).2.1 → R st → R c → Q st → Q c → Q (Spqr.spqrSend st c).2.1
  spqrSendMsg : ∀ st c, R (Spqr.spqrSend st c).2.2 → R st → R c → Q st → Q c → Q (Spqr.spqrSend st c).2.2
  spqrRecvState : ∀ st m idx r, Spqr.spqrRecv st m idx = some r → R r.1 → R st → R m →
    Q st → Q m → Q r.1
  spqrRecvKey : ∀ st m idx r, Spqr.spqrRecv st m idx = some r → R r.2 → R st → R m →
    Q st → Q m → Q r.2
  spqrInitProj : ∀ x : Spqr.InitState.SubF Bytes, R x.pack → Q x.pack → Q x.authKey ∧ Q x.params
  spqrSendProj : ∀ x : Spqr.SendState.SubF Bytes, R x.pack → Q x.pack → Q x.st ∧ Q x.coins
  spqrRecvProj : ∀ x : Spqr.RecvState.SubF Bytes, R x.pack → Q x.pack → Q x.st ∧ Q x.msg
  trWire : ∀ (w : TrWire.TrWireMsg.SubF Bytes), R w.pack →
    R w.senderRatchetKey → R w.ciphertext → R w.pqRatchet →
    Q w.senderRatchetKey → Q w.ciphertext → Q w.pqRatchet → Q w.pack
  trWireProj : ∀ (w : TrWire.TrWireMsg.SubF Bytes), R w.pack → Q w.pack →
    Q w.senderRatchetKey ∧ Q w.ciphertext ∧ Q w.pqRatchet

local macro "ak_simp" h:ident th:Lean.Parser.Tactic.simpLemma : tactic =>
  `(tactic| simp only [DY.Libsignal.Composed.attackerKnowledge.internal, $th,
    SubAttackerKnowledge.combine'_pred, Fixpoint.combine] at $h:ident)

local macro "ak_step" h:ident ak:Lean.Parser.Tactic.simpLemma "," pred:Lean.Parser.Tactic.rwRule : tactic =>
  `(tactic| (dsimp [$ak] at $h:ident; rw [$pred] at $h:ident))

theorem attackerKnowledge_implies_and {R Q : Bytes → Prop}
    (hR : SubAttackerKnowledge.Implies AttackerKnowledge.attackerKnowledge R)
    (ops : AttackerClosureOpsOn R Q) :
    SubAttackerKnowledge.Implies AttackerKnowledge.attackerKnowledge (fun x => R x ∧ Q x) := by
  change SubAttackerKnowledge.Implies DY.Libsignal.Composed.attackerKnowledge (fun x => R x ∧ Q x)
  dsimp [DY.Libsignal.Composed.attackerKnowledge]; apply SubAttackerKnowledge.combine.implies
  intro id b hr
  have hpred : AttackerKnowledge.attackerKnowledge.pred (fun x => R x ∧ Q x) b :=
    (inferInstance : AttackerKnowledge.HasStep (DY.Libsignal.Composed.attackerKnowledge.internal id)
      (SubAttackerKnowledge.combine DY.Libsignal.Composed.attackerKnowledge.internal)).pf _ b hr
  have hRb : R b := hR b
    (AttackerKnowledge.attackerKnowledge.pred_isMonotonic (fun x => R x ∧ Q x) R (fun _ h => h.1) b hpred)
  refine ⟨hRb, ?_⟩
  rcases id with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hlt⟩
  · ak_step hr DY.Libsignal.Composed.attackerKnowledge.internal, DY.Random.attKnowsRand_pred; exact hr.elim
  · ak_simp hr Literal.attackerKnowledge; rcases hr with ⟨⟨_ | n, hlt'⟩, hr⟩ <;> try omega
    ak_step hr Literal.attackerKnowledge.internal, DY.Literal.literalToBytes.attackerKnowledge_pred
    rcases hr with ⟨bs, rfl⟩; exact ops.lit bs hRb
  · ak_simp hr Concat.attackerKnowledge; rcases hr with ⟨⟨_ | _ | _ | n, hlt'⟩, hr⟩ <;> try omega
    · ak_step hr Concat.attackerKnowledge.internal, DY.Concat.concat.attackerKnowledge_pred
      rcases hr with ⟨l, r, rfl, hl, hr⟩; exact ops.concat l r hRb hl.1 hr.1 hl.2 hr.2
    · ak_step hr Concat.attackerKnowledge.internal, DY.Concat.splitLeft.attackerKnowledge_pred
      rcases hr with ⟨inp, r, idx, hsp, hinp⟩
      rw [← Concat.concat_split inp idx b r hsp.symm] at hinp; exact ops.splitLeft b r hRb hinp.1 hinp.2
    · ak_step hr Concat.attackerKnowledge.internal, DY.Concat.splitRight.attackerKnowledge_pred
      rcases hr with ⟨inp, l, idx, hsp, hinp⟩
      rw [← Concat.concat_split inp idx l b hsp.symm] at hinp; exact ops.splitRight l b hRb hinp.1 hinp.2
  · ak_simp hr DiffieHellman.attackerKnowledge; rcases hr with ⟨⟨_ | _ | n, hlt'⟩, hr⟩ <;> try omega
    · ak_step hr DiffieHellman.attackerKnowledge.internal, DY.DiffieHellman.dhPk.attackerKnowledge_pred
      rcases hr with ⟨sk, rfl, hsk⟩; exact ops.dhPk sk hRb hsk.1 hsk.2
    · ak_step hr DiffieHellman.attackerKnowledge.internal, DY.DiffieHellman.dh.attackerKnowledge_pred
      rcases hr with ⟨pk, sk, rfl, hpk, hsk⟩; exact ops.dh pk sk hRb hpk.1 hsk.1 hpk.2 hsk.2
  · ak_simp hr KdfExtract.attackerKnowledge; rcases hr with ⟨⟨_ | n, hlt'⟩, hr⟩ <;> try omega
    ak_step hr KdfExtract.attackerKnowledge.internal, DY.KdfExtract.kdfExtract.attackerKnowledge_pred
    rcases hr with ⟨s, m, rfl, hs, hm⟩; exact ops.kdf s m hRb hs.1 hm.1 hs.2 hm.2
  · ak_simp hr SymEnc.attackerKnowledge; rcases hr with ⟨⟨_ | _ | n, hlt'⟩, hr⟩ <;> try omega
    · rcases hr with ⟨k, iv, m, rfl, hk, hiv, hm⟩; exact ops.symEnc k iv m hRb hk.1 hiv.1 hm.1 hk.2 hiv.2 hm.2
    · rcases hr with ⟨k, iv, ct, hdec, hk, hiv, hct⟩
      exact ops.symDec k iv ct b hdec.symm hRb hk.1 hiv.1 hct.1 hk.2 hiv.2 hct.2
  · ak_simp hr Trunc.attackerKnowledge; rcases hr with ⟨⟨_ | n, hlt'⟩, hr⟩ <;> try omega
    rcases hr with ⟨m, rfl, hm⟩; exact ops.trunc m hRb hm.1 hm.2
  · ak_simp hr X25519.attackerKnowledge; rcases hr with ⟨⟨_ | _ | n, hlt'⟩, hr⟩ <;> try omega
    · rcases hr with ⟨key, v, t, rfl, hkey⟩; exact ops.x25519Var key v t hRb hkey.1 hkey.2
    · rcases hr with ⟨x, hx, rfl⟩; exact ops.x25519Unvar x hRb hx.1 hx.2
  · ak_simp hr PQKem.attackerKnowledge; rcases hr with ⟨⟨_ | _ | _ | _ | _ | n, hlt'⟩, hr⟩ <;> try omega
    · rcases hr with ⟨sk, rfl, hsk⟩; exact ops.kemPk sk hRb hsk.1 hsk.2
    · rcases hr with ⟨pk, e, _, heq, hpk, he⟩
      have h1 : b = (PQKem.kemEncap pk e).1 := congrArg Prod.fst heq
      rw [h1] at hRb ⊢; exact ops.kemEncapFst pk e hRb hpk.1 he.1 hpk.2 he.2
    · rcases hr with ⟨pk, e, _, heq, hpk, he⟩
      have h2 : b = (PQKem.kemEncap pk e).2 := congrArg Prod.snd heq
      rw [h2] at hRb ⊢; exact ops.kemEncapSnd pk e hRb hpk.1 he.1 hpk.2 he.2
    · rcases hr with ⟨sk, ct, hdec, hsk, hct⟩; exact ops.kemDecap sk ct b hdec.symm hRb hsk.1 hct.1 hsk.2 hct.2
    · rcases hr with ⟨sk, ct, rfl, hsk, hct⟩; exact ops.kemRej sk ct hRb hsk.1 hct.1 hsk.2 hct.2
  · ak_simp hr Signature.attackerKnowledge; rcases hr with ⟨⟨_ | _ | n, hlt'⟩, hr⟩ <;> try omega
    · ak_step hr Signature.attackerKnowledge.internal, DY.Signature.vk.attackerKnowledge_pred
      rcases hr with ⟨sk, rfl, hsk⟩; exact ops.vk sk hRb hsk.1 hsk.2
    · ak_step hr Signature.attackerKnowledge.internal, DY.Signature.sign.attackerKnowledge_pred
      rcases hr with ⟨sk, n, m, rfl, hsk, hn, hm⟩; exact ops.sign sk n m hRb hsk.1 hn.1 hm.1 hsk.2 hn.2 hm.2
  · ak_simp hr Spqr.attackerKnowledge; rcases hr with ⟨⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hlt'⟩, hr⟩ <;> try omega
    · rcases hr with ⟨a, p, rfl, ha, hp⟩; exact ops.spqrInit a p hRb ha.1 hp.1 ha.2 hp.2
    · rcases hr with ⟨a, p, idx, rfl, ha, hp, hidx⟩
      exact ops.spqrChainKey a p idx hRb ha.1 hp.1 hidx.1 ha.2 hp.2 hidx.2
    · rcases hr with ⟨st, c, rfl, hst, hc⟩; exact ops.spqrSendState st c hRb hst.1 hc.1 hst.2 hc.2
    · rcases hr with ⟨st, c, rfl, hst, hc⟩; exact ops.spqrSendKey st c hRb hst.1 hc.1 hst.2 hc.2
    · rcases hr with ⟨st, c, rfl, hst, hc⟩; exact ops.spqrSendMsg st c hRb hst.1 hc.1 hst.2 hc.2
    · rcases hr with ⟨st, m, idx, r, hrecv, rfl, hst, hm⟩
      exact ops.spqrRecvState st m idx r hrecv hRb hst.1 hm.1 hst.2 hm.2
    · rcases hr with ⟨st, m, idx, r, hrecv, rfl, hst, hm⟩
      exact ops.spqrRecvKey st m idx r hrecv hRb hst.1 hm.1 hst.2 hm.2
    · rcases hr with (⟨x, hx, rfl | rfl⟩ | ⟨x, hx, rfl | rfl⟩ | ⟨x, hx, rfl | rfl⟩)
      · exact (ops.spqrInitProj x hx.1 hx.2).1
      · exact (ops.spqrInitProj x hx.1 hx.2).2
      · exact (ops.spqrSendProj x hx.1 hx.2).1
      · exact (ops.spqrSendProj x hx.1 hx.2).2
      · exact (ops.spqrRecvProj x hx.1 hx.2).1
      · exact (ops.spqrRecvProj x hx.1 hx.2).2
  · ak_simp hr TrWire.attackerKnowledge; rcases hr with ⟨⟨_ | _ | n, hlt'⟩, hr⟩ <;> try omega
    · rcases hr with ⟨w, rfl, hrk, hct, hpq⟩
      exact ops.trWire w hRb hrk.1 hct.1 hpq.1 hrk.2 hct.2 hpq.2
    · rcases hr with ⟨w, hw, rfl | rfl | rfl⟩
      · exact (ops.trWireProj w hw.1 hw.2).1
      · exact (ops.trWireProj w hw.1 hw.2).2.1
      · exact (ops.trWireProj w hw.1 hw.2).2.2
  · omega

theorem attackerKnowledge_implies_of_ops {Q : Bytes → Prop}
    (ops : AttackerClosureOpsOn (fun _ => True) Q) :
    SubAttackerKnowledge.Implies AttackerKnowledge.attackerKnowledge Q := fun b hb =>
  (attackerKnowledge_implies_and (fun _ _ => trivial) ops b
    (AttackerKnowledge.attackerKnowledge.pred_isMonotonic Q (fun x => True ∧ Q x)
      (fun _ h => ⟨trivial, h⟩) b hb)).2

private theorem baseAttackerKnows_append_false {E : Type} [ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E) (b : Bytes)
    (h0 : BaseAttackerKnowledge.attackerKnows.attackerKnows tr (TraceEntryHas.inj e) b = False) :
    Trace.BaseAttackerKnows (tr.append e) b ↔ Trace.BaseAttackerKnows tr b := by
  rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2, h0]; exact iff_of_eq (false_or _)

theorem baseAttackerKnows_append_net (tr : ExecTrace) (msg b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (Network.ExecEntryT.mk msg)) b ↔
      b = msg ∨ Trace.BaseAttackerKnows tr b := by
  have h0 : BaseAttackerKnowledge.attackerKnows.attackerKnows tr
      (TraceEntryHas.inj (Network.ExecEntryT.mk msg)) b = (b = msg) :=
    (DY.SubBaseAttackerKnowledge.combine_attackerKnows
      DY.Libsignal.Composed.baseAttackerKnowledge.internal tr _ b).trans
      (DY.Network.baseAttackerKnowledge_attackerKnows tr ⟨msg⟩ b)
  rw [DY.Trace.append_eq_1, DY.Trace.BaseAttackerKnows_eq_2, h0]

theorem baseAttackerKnows_append_rnd (tr : ExecTrace) (n : Nat) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (Random.ExecEntryT.mk n)) b ↔ Trace.BaseAttackerKnows tr b :=
  baseAttackerKnows_append_false tr _ b
    ((DY.SubBaseAttackerKnowledge.combine_attackerKnows
        DY.Libsignal.Composed.baseAttackerKnowledge.internal tr _ b).trans
      (DY.Random.baseAttackerKnowledge_attackerKnows tr ⟨n⟩ b))

theorem baseAttackerKnows_append_trEv (tr : ExecTrace) (ev : TREvent) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (ProtocolEvent.ExecEntryT.mk ev)) b ↔
      Trace.BaseAttackerKnows tr b :=
  baseAttackerKnows_append_false tr _ b
    ((DY.SubBaseAttackerKnowledge.combine_attackerKnows
        DY.Libsignal.Composed.baseAttackerKnowledge.internal tr _ b).trans
      (DY.ProtocolEvent.baseAttackerKnowledge_attackerKnows TREvent tr ⟨ev⟩ b))

theorem baseAttackerKnows_append_pqEv (tr : ExecTrace) (ev : PQXDHEvent) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (ProtocolEvent.ExecEntryT.mk ev)) b ↔
      Trace.BaseAttackerKnows tr b :=
  baseAttackerKnows_append_false tr _ b
    ((DY.SubBaseAttackerKnowledge.combine_attackerKnows
        DY.Libsignal.Composed.baseAttackerKnowledge.internal tr _ b).trans
      (DY.ProtocolEvent.baseAttackerKnowledge_attackerKnows PQXDHEvent tr ⟨ev⟩ b))

theorem baseAttackerKnows_append_cEv (tr : ExecTrace) (ev : ComposedEvent) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (ProtocolEvent.ExecEntryT.mk ev)) b ↔
      Trace.BaseAttackerKnows tr b :=
  baseAttackerKnows_append_false tr _ b
    ((DY.SubBaseAttackerKnowledge.combine_attackerKnows
        DY.Libsignal.Composed.baseAttackerKnowledge.internal tr _ b).trans
      (DY.ProtocolEvent.baseAttackerKnowledge_attackerKnows ComposedEvent tr ⟨ev⟩ b))

theorem baseAttackerKnows_append_trSt (tr : ExecTrace) (e : TRStEntry) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append e) b ↔ Trace.BaseAttackerKnows tr b :=
  baseAttackerKnows_append_false tr e b (by
    let ent : ExecTrace.Entry := TraceEntryHas.inj e
    exact (((DY.SubBaseAttackerKnowledge.combine_attackerKnows _ tr ent b).trans
      (DY.SubBaseAttackerKnowledge.combine_attackerKnows _ tr ent.entry b)).trans
      (DY.SubBaseAttackerKnowledge.combine_attackerKnows _ tr ent.entry.entry b)).trans
      (DY.PersistentGlobalState.State.baseAttackerKnowledge_attackerKnows _ tr e b))

theorem baseAttackerKnows_append_pqSt (tr : ExecTrace) (e : PQXDHStEntry) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append e) b ↔ Trace.BaseAttackerKnows tr b :=
  baseAttackerKnows_append_false tr e b (by
    let ent : ExecTrace.Entry := TraceEntryHas.inj e
    exact (((DY.SubBaseAttackerKnowledge.combine_attackerKnows _ tr ent b).trans
      (DY.SubBaseAttackerKnowledge.combine_attackerKnows _ tr ent.entry b)).trans
      (DY.SubBaseAttackerKnowledge.combine_attackerKnows _ tr ent.entry.entry b)).trans
      (DY.PersistentGlobalState.State.baseAttackerKnowledge_attackerKnows _ tr e b))

end Symbolic.Proofs.DyWP.ComposedWP
