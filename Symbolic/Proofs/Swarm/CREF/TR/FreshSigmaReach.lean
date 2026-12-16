/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma -- proof-setup: allow-public-import
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.EquationalTheory.DiffieHellman
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.SharedTactics
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg

/-!
# Timestamp Bounds Along Reachable Composed Traces

Establishes `TracefulLt` across all composed protocol transitions and proves
`traceEntriesLt_of_reachable`: every entry of a reachable trace of length at most `ts` has random
timestamps strictly below `ts`.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.TR.FreshSigma

open DY.ProtocolEvent (logEvent_eq_1)
open Symbolic.Swarm.COMPOSED.CompTrace (baseAttackerKnows_append_rnd
  baseAttackerKnows_append_net baseAttackerKnows_append_trSt baseAttackerKnows_append_pqSt
  baseAttackerKnows_append_trEv baseAttackerKnows_append_pqEv baseAttackerKnows_append_cEv)
open Symbolic.Swarm.COMPOSED.CompPresPQXDH (dhSkOf_eq_some kemPkInvert_eq_some)

cref_open
open Symbolic.Swarm.CREF.TR
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg parseTrSignalMsg PendingDecrypt
  RecvChain SessionInfo KeyComponent KeyDir hmac createChain kdfCk zeroSalt consumeMessageKey
  findRecvChain setRecvChain recvChainFor)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent KeyKind BundleHandles BobKeyHandles
  PreKeyMsgHandles HandshakeKeys AliceHandshakeOut BobHandshakeOut agree pqxdhIkm pqxdhKdf
  pqxdhLabel aliceAgreement bobAgreement extractDhSecretKey serializedIk)

private theorem proj_inj {E : Type} [ExecTraceTypes.Has E] (e : E) :
    (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = some e := by
  rw [TraceEntryHas.inj_proj_eq]

/-! ## `TracefulLt` combinators and primitive actions -/

@[expose] def TracefulLt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts : Nat) {α : Type} (Q : α → Prop) (x : Traceful α) : Prop :=
  ∀ tr : ExecTrace, (x.run tr).2.val.length ≤ ts → TraceEntriesLt i S g ts tr →
    TraceEntriesLt i S g ts (x.run tr).2.val ∧ ∀ a, (x.run tr).1 = some a → Q a

@[expose] def TRSignalMsgStampsLt (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) (msg : TRSignalMsg) : Prop :=
  StampsLt i S g ts msg.wire ∧ StampsLt i S g ts msg.mac ∧
  StampsLt i S g ts msg.ratchetKey ∧ StampsLt i S g ts msg.ciphertext ∧
  StampsLt i S g ts msg.pqRatchet

@[expose] def ChainStampsLt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts : Nat) (c : RecvChain) : Prop :=
  StampsLt i S g ts c.ratchetKey ∧ StampsLt i S g ts c.chainKey

@[expose] def AliceHandshakeOk (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts : Nat) (o : AliceHandshakeOut) : Prop :=
  StampsLt i S g ts o.ikA ∧ StampsLt i S g ts o.ikB ∧ StampsLt i S g ts o.spk ∧
  StampsLt i S g ts o.pqpk ∧ (∀ opk, o.opk = some opk → StampsLt i S g ts opk) ∧
  StampsLt i S g ts o.ek ∧ StampsLt i S g ts o.ct ∧ StampsLt i S g ts o.keys.rk ∧
  StampsLt i S g ts o.keys.ck ∧ StampsLt i S g ts o.keys.pqr

@[expose] def BobHandshakeOk (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts : Nat) (o : BobHandshakeOut) : Prop :=
  StampsLt i S g ts o.ikA ∧ StampsLt i S g ts o.ikB ∧ StampsLt i S g ts o.spkSk ∧
  StampsLt i S g ts o.keys.rk ∧ StampsLt i S g ts o.keys.ck ∧ StampsLt i S g ts o.keys.pqr ∧
  StampsLt i S g ts o.ek

section TracefulLtLemmas

variable {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat}

private theorem tPure {α : Type} {Q : α → Prop} {a : α} (ha : Q a) :
    TracefulLt i S g ts Q (Pure.pure a) :=
  fun _ _ htr => by simp only [Traceful.run_pure]; exact ⟨htr, fun _ hb => by cases hb; exact ha⟩

private theorem tFail {α : Type} {Q : α → Prop} :
    TracefulLt i S g ts Q (failure : Traceful α) :=
  fun _ _ htr => by simp only [Traceful.run_failure]; exact ⟨htr, fun _ hb => by cases hb⟩

private theorem tBind {α β : Type} {Q₁ : α → Prop} {Q₂ : β → Prop}
    {x : Traceful α} {f : α → Traceful β}
    (hx : TracefulLt i S g ts Q₁ x) (hf : ∀ a, Q₁ a → TracefulLt i S g ts Q₂ (f a)) :
    TracefulLt i S g ts Q₂ (x >>= f) := by
  intro tr hlen htr; rw [run_bind_snd] at hlen ⊢; rw [run_bind_fst]; revert hlen
  cases h1 : (x.run tr).1 with
  | none => intro hlen; exact ⟨(hx tr hlen htr).1, fun _ hb => by cases hb⟩
  | some a =>
    intro hlen
    have hle2 := DY.Trace.length_le _ _ ((f a).run (x.run tr).2.val).2.property
    have h1' := hx tr (Nat.le_trans hle2 hlen) htr
    exact hf a (h1'.2 a h1) (x.run tr).2.val hlen h1'.1

private theorem tGuard (p : Prop) {_ : Decidable p} :
    TracefulLt i S g ts (fun _ => True) (@_root_.guard Traceful _ p _) := by
  unfold _root_.guard; split
  · exact tPure trivial
  · exact tFail

private theorem tReadOnly {α : Type} {x : Traceful α} (ht : ∀ tr, (x.run tr).2.val = tr) :
    TracefulLt i S g ts (fun _ => True) x :=
  fun tr _ htr => by rw [ht tr]; exact ⟨htr, fun _ _ => trivial⟩

private theorem tGetEntry {E : Type} [ExecTraceTypes.Has E] {P : E → Prop}
    (hp : ∀ tr, TraceEntriesLt i S g ts tr → ∀ j e, (tr.at? j : Option E) = some e → P e)
    (j : Nat) : TracefulLt i S g ts P (DY.getEntry j) := fun tr _ htr => by
  simp only [DY.getEntry_eq_1, Traceful.run_mk]; exact ⟨htr, fun e he => hp tr htr j e he⟩

private theorem tRecv (j : Nat) :
    TracefulLt i S g ts (StampsLt i S g ts) (Network.receiveMessage j) := by
  simp only [DY.Network.receiveMessage_eq_1]
  exact tBind (tGetEntry (fun _ h _ _ => traceEntriesLt_at?_net h) j) fun _ he => tPure he

private theorem tGetLocal {St : Type}
    [ExecTraceTypes.Has (PersistentLocalState.State.ExecEntryT St)] {P : St → Prop}
    (hp : ∀ tr, TraceEntriesLt i S g ts tr →
      ∀ j (e : DY.PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState St)),
        (tr.at? j : Option (DY.PersistentGlobalState.State.ExecEntryT
          (PersistentLocalState.LocalState St))) = some e → P e.st.state)
    (p : Participant) (j : Nat) :
    TracefulLt i S g ts P (PersistentLocalState.getLocalState p j) := by
  simp only [DY.PersistentLocalState.getLocalState_eq_1,
    DY.PersistentGlobalState.getGlobalState_eq_1]
  exact tBind (tBind (tGetEntry hp j) fun _ he =>
      tPure (Q := fun ls : PersistentLocalState.LocalState St => P ls.state) he)
    fun _ hst => tBind (tGuard _) fun _ _ => tPure hst

private theorem tGetKey (p : Participant) (stateIdx : Nat) (kind : KeyKind) :
    TracefulLt i S g ts (StampsLt i S g ts) (DY.Libsignal.PQXDH.getKey p stateIdx kind) := by
  unfold DY.Libsignal.PQXDH.getKey
  exact tBind (tGetLocal (St := PQXDHState) (fun _ h _ _ => traceEntriesLt_at?_pqst h) p stateIdx)
    fun _ hst => tBind (tGuard _) fun _ _ => tPure hst

private theorem tLookupId (p : Participant) (regIdx : Nat) :
    TracefulLt i S g ts (fun kv : DY.Bytes × DY.Bytes =>
      StampsLt i S g ts kv.1 ∧ StampsLt i S g ts kv.2)
      (DY.Libsignal.PQXDH.lookupIdentity p regIdx) := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  refine tBind (tGetEntry (fun _ h _ _ => traceEntriesLt_at?_pqev h) regIdx) fun e he => ?_
  cases hev : e.ev with
  | IdentityRegistered p' _ _ _ =>
    rw [hev] at he; exact tBind (tGuard (p' = p)) fun _ _ => tPure he
  | _ => exact tFail

private theorem entryStampsLt_mk {ent : ExecTrace.Entry}
    (h1 : ∀ e : Network.ExecEntryT, TraceEntryHas.proj ent = some e → StampsLt i S g ts e.msg :=
      by intro _ h; cases h)
    (h2 : ∀ e : StEntry, TraceEntryHas.proj ent = some e → StateStampsLt i S g ts e.st.state :=
      by intro _ h; cases h)
    (h3 : ∀ e : TREntry, TraceEntryHas.proj ent = some e → EventStampsLt i S g ts e.ev :=
      by intro _ h; cases h)
    (h4 : ∀ e : PQStEntry, TraceEntryHas.proj ent = some e → StampsLt i S g ts e.st.state.sk :=
      by intro _ h; cases h)
    (h5 : ∀ e : PQEvEntry, TraceEntryHas.proj ent = some e → PQEventStampsLt i S g ts e.ev :=
      by intro _ h; cases h)
    (h6 : ∀ e : CEvEntry, TraceEntryHas.proj ent = some e → CEventStampsLt i S g ts e.ev :=
      by intro _ h; cases h) : EntryStampsLt i S g ts ent := ⟨h1, h2, h3, h4, h5, h6⟩

private theorem tAppend {E : Type} [ExecTraceTypes.Has E] (e : E)
    (hbak : ∀ tr, TraceEntriesLt i S g ts tr →
      ∀ b, DY.Trace.BaseAttackerKnows (tr.append e) b → StampsLt i S g ts b)
    (he : EntryStampsLt i S g ts (TraceEntryHas.inj e)) :
    TracefulLt i S g ts (fun _ => True) (DY.appendEntry e) := fun tr _ htr => by
  simp only [DY.appendEntry_eq_1, Traceful.run_mk]
  exact ⟨traceEntriesLt_append (hbak tr htr) he htr, fun _ _ => trivial⟩

theorem TracefulLt.genRand (n : Nat) :
    TracefulLt i S g ts (StampsLt i S g ts) (DY.Random.genRand n) := by
  intro tr hlen htr
  have hg1 : ((DY.Random.genRand n).run tr).1 = some (randTerm tr.length n) := by
    rw [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, run_bind_fst, Traceful.run_mk]
    dsimp only; rw [Traceful.run_pure]; rfl
  have hg2 : ((DY.Random.genRand n).run tr).2.val = tr.append (DY.Random.ExecEntryT.mk n) := by
    rw [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, run_bind_snd, Traceful.run_mk]
    dsimp only; rw [Traceful.run_pure]
  rw [hg2] at hlen ⊢; rw [hg1]
  have hlt : tr.length < ts := by
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hlen; omega
  exact ⟨traceEntriesLt_append (fun b hb => htr.1 b ((baseAttackerKnows_append_rnd tr n b).mp hb))
      entryStampsLt_mk htr,
    fun _ ha => by cases ha; exact stampsLt_rand_of_lt i S g n hlt⟩

private theorem tSend {msg : DY.Bytes} (hm : StampsLt i S g ts msg) :
    TracefulLt i S g ts (fun _ => True) (Network.sendMessage msg) := by
  rw [DY.Network.sendMessage_eq_1]
  exact tAppend (Network.ExecEntryT.mk msg)
    (fun tr htr b hb => ((baseAttackerKnows_append_net tr msg b).mp hb).elim (· ▸ hm) (htr.1 b))
    (entryStampsLt_mk (h1 := fun _ h => by rw [proj_inj] at h; cases h; exact hm))

private theorem tStore (p : Participant) {st : TRState} (hst : StateStampsLt i S g ts st) :
    TracefulLt i S g ts (fun _ => True) (PersistentLocalState.storeLocalState p st) := by
  rw [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1]
  exact tAppend ({ st := ⟨p, st⟩ } : StEntry)
    (fun tr htr b hb => htr.1 b ((baseAttackerKnows_append_trSt tr p st b).mp hb))
    (entryStampsLt_mk (h2 := fun _ h => by rw [proj_inj] at h; cases h; exact hst))

private theorem tStorePQ (p : Participant) {st : PQXDHState} (hsk : StampsLt i S g ts st.sk) :
    TracefulLt i S g ts (fun _ => True) (PersistentLocalState.storeLocalState p st) := by
  rw [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1]
  exact tAppend ({ st := ⟨p, st⟩ } : PQStEntry)
    (fun tr htr b hb => htr.1 b ((baseAttackerKnows_append_pqSt tr p st b).mp hb))
    (entryStampsLt_mk (h4 := fun _ h => by rw [proj_inj] at h; cases h; exact hsk))

private theorem tLogEv {ev : TREvent} (hev : EventStampsLt i S g ts ev) :
    TracefulLt i S g ts (fun _ => True) (DY.ProtocolEvent.logEvent ev) := by
  rw [logEvent_eq_1]
  exact tBind (tAppend (⟨ev⟩ : TREntry)
      (fun tr htr b hb => htr.1 b ((baseAttackerKnows_append_trEv tr ev b).mp hb))
      (entryStampsLt_mk (h3 := fun _ h => by rw [proj_inj] at h; cases h; exact hev)))
    fun _ _ => tPure trivial

private theorem tLogPQ {ev : PQXDHEvent} (hev : PQEventStampsLt i S g ts ev) :
    TracefulLt i S g ts (fun _ => True) (DY.ProtocolEvent.logEvent ev) := by
  rw [logEvent_eq_1]
  exact tBind (tAppend (⟨ev⟩ : PQEvEntry)
      (fun tr htr b hb => htr.1 b ((baseAttackerKnows_append_pqEv tr ev b).mp hb))
      (entryStampsLt_mk (h5 := fun _ h => by rw [proj_inj] at h; cases h; exact hev)))
    fun _ _ => tPure trivial

private theorem tLogC {ev : ComposedEvent} (hev : CEventStampsLt i S g ts ev) :
    TracefulLt i S g ts (fun _ => True) (DY.ProtocolEvent.logEvent ev) := by
  rw [logEvent_eq_1]
  exact tBind (tAppend (⟨ev⟩ : CEvEntry)
      (fun tr htr b hb => htr.1 b ((baseAttackerKnows_append_cEv tr ev b).mp hb))
      (entryStampsLt_mk (h6 := fun _ h => by rw [proj_inj] at h; cases h; exact hev)))
    fun _ _ => tPure trivial

private theorem tLen :
    TracefulLt i S g ts (fun _ => True) DY.Libsignal.TripleRatchet.traceLength :=
  tReadOnly fun _ => by unfold DY.Libsignal.TripleRatchet.traceLength; rw [Traceful.run_mk]

private theorem tGuardTr (p : ExecTrace → Bool) :
    TracefulLt i S g ts (fun _ => True) (DY.Libsignal.TripleRatchet.guardTrace p) :=
  tReadOnly fun _ => by unfold DY.Libsignal.TripleRatchet.guardTrace; rw [Traceful.run_mk]

private theorem tReq (p : ExecTrace → Bool) :
    TracefulLt i S g ts (fun _ => True) (DY.Libsignal.PQXDH.guardTrace p) :=
  tReadOnly fun _ => by unfold DY.Libsignal.PQXDH.guardTrace; rw [Traceful.run_mk]

/-! ## Triple Ratchet and PQXDH helpers -/

theorem stampsLt_parseTrSignalMsg {t : DY.Bytes} {msg : TRSignalMsg}
    (ht : StampsLt i S g ts t) (hp : parseTrSignalMsg t = some msg) :
    TRSignalMsgStampsLt i S g ts msg := by
  unfold parseTrSignalMsg at hp; simp only [bind, Option.bind] at hp
  split at hp <;> try cases hp
  next p hsp =>
  rcases p with ⟨wire, mac⟩
  rw [← DY.Concat.concat_split t (t.length - DY.Trunc.trunc8Length) wire mac hsp] at ht
  obtain ⟨hw, hm⟩ := (stampsLt_concat_pack i S g ts ⟨wire, mac⟩).mp ht
  dsimp only at hp; split at hp <;> try cases hp
  next x hx =>
  have hpv := DY.Bytes.pack_view? DY.TrWire.TrWireMsg.SubF wire
  change wire.view? DY.TrWire.TrWireMsg.SubF = some x at hx; rw [hx] at hpv
  have hwf := hw; rw [← hpv] at hwf
  obtain ⟨hrk, hct, hpq⟩ := (stampsLt_trWire_pack i S g ts x).mp hwf
  exact ⟨hw, hm, hrk, hct, hpq⟩

theorem TracefulLt.receiveSignalMsg (msgIdx : Nat) :
    TracefulLt i S g ts (TRSignalMsgStampsLt i S g ts)
      (DY.Libsignal.TripleRatchet.receiveSignalMsg msgIdx) := by
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg
  refine tBind (tRecv msgIdx) fun _ ht => ?_
  split
  · next _ hp => exact tBind (tGuard _) fun _ _ => tPure (stampsLt_parseTrSignalMsg ht hp)
  · exact tFail

theorem stampsLt_recvChainFor {st : TRState} {pk : DY.Bytes} {c : RecvChain} {b : Bool}
    (hst : StateStampsLt i S g ts st) (hpk : StampsLt i S g ts pk)
    (hr : recvChainFor st.toDRState pk = some (c, b)) : ChainStampsLt i S g ts c := by
  unfold recvChainFor at hr; split at hr
  · next _ hf => cases hr; exact hst.2.2.2.2.2.2 c (List.mem_of_find?_eq_some hf)
  · split at hr
    · cases hr
    · cases hr; exact ⟨hpk, (stampsLt_createChain hst.2.2.1 hpk hst.2.2.2.1).2⟩

theorem stampsLt_consumeMessageKey {c c' : RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (hc : ChainStampsLt i S g ts c) (hcm : consumeMessageKey c counter = some (seed, c')) :
    StampsLt i S g ts seed ∧ ChainStampsLt i S g ts c' := by
  unfold consumeMessageKey at hcm
  split at hcm <;> try cases hcm
  split at hcm <;> try cases hcm
  split at hcm
  · cases hcm
  · simp only [Option.some.injEq, Prod.mk.injEq] at hcm; rcases hcm with ⟨rfl, rfl⟩
    have hck := stampsLt_kdfCk (stampsLt_chainKeyAt (counter.toNat - c.index.toNat) hc.2)
    exact ⟨hck.2, hc.1, hck.1⟩

private theorem stateStampsLt_setRecvChain {st : TRState} {c' : RecvChain} {spqr' : DY.Bytes}
    (hst : StateStampsLt i S g ts st) (hc' : ChainStampsLt i S g ts c')
    (hspqr' : StampsLt i S g ts spqr') :
    StateStampsLt i S g ts { st with recv := setRecvChain st.recv c', spqr := spqr' } := by
  refine ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hspqr', fun c hc => ?_⟩
  obtain ⟨c₀, hc₀, heq⟩ := List.mem_map.mp hc
  split at heq
  · subst heq; exact hc'
  · subst heq; exact hst.2.2.2.2.2.2 c₀ hc₀

private theorem tEnsureChain {st : TRState} {pk : DY.Bytes}
    (hst : StateStampsLt i S g ts st) (hpk : StampsLt i S g ts pk) :
    TracefulLt i S g ts (fun p : TRState × RecvChain × Bool =>
      StateStampsLt i S g ts p.1 ∧ ChainStampsLt i S g ts p.2.1 ∧ p.1.sid = st.sid)
      (DY.Libsignal.TripleRatchet.ensureReceiverChain st pk) := by
  sym_zeta_simp [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]; split
  · next _ hr => exact tPure ⟨hst, stampsLt_recvChainFor hst hpk hr, rfl⟩
  · sym_zeta_simp [DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
    refine tBind (Q₁ := fun p : TRState × RecvChain =>
        StateStampsLt i S g ts p.1 ∧ ChainStampsLt i S g ts p.2 ∧ p.1.sid = st.sid)
      (tBind (tGuard _) fun _ _ => tBind (TracefulLt.genRand 32) fun dhs hdhs => ?_)
      fun ⟨_, _⟩ h => tPure h
    have hc1 := stampsLt_createChain hst.2.2.1 hpk hst.2.2.2.1
    have hc2 := stampsLt_createChain hc1.1 hpk hdhs
    refine tPure ⟨⟨hst.1, hst.2.1, hc2.1, hdhs, hc2.2, hst.2.2.2.2.2.1, fun c' hc' => ?_⟩,
      ⟨hpk, hc1.2⟩, rfl⟩
    rcases List.mem_append.mp (List.mem_of_mem_drop hc') with hm | hm
    · exact hst.2.2.2.2.2.2 c' hm
    · rcases List.mem_singleton.mp hm with rfl; exact ⟨hpk, hc1.2⟩
  · exact tFail

private theorem tVerifyDec {st : TRState} {msg : TRSignalMsg} {pqSalt seed : DY.Bytes}
    (hmsg : TRSignalMsgStampsLt i S g ts msg) :
    TracefulLt i S g ts (StampsLt i S g ts)
      (DY.Libsignal.TripleRatchet.verifyMacAndDecrypt st msg pqSalt seed) := by
  unfold DY.Libsignal.TripleRatchet.verifyMacAndDecrypt
  refine tBind (tGuard _) fun _ _ => fun _ _ htr => ?_
  dsimp [liftM, monadLift, MonadLift.monadLift]; simp only [Traceful.run_mk]
  exact ⟨htr, fun _ hm => stampsLt_symDec hm hmsg.2.2.2.1⟩

private theorem tLogSkipped (s : SessionInfo) (pk : DY.Bytes) (rIdx src : Nat)
    (hpk : StampsLt i S g ts pk) : ∀ (ck : DY.Bytes) (n : UInt32) (k : Nat),
      StampsLt i S g ts ck → TracefulLt i S g ts (fun _ => True)
        (DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx src ck n k)
  | _, _, 0, _ => by unfold DY.Libsignal.TripleRatchet.logSkippedKeys; exact tPure trivial
  | ck, n, k + 1, hck => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys
    have hkdf := stampsLt_kdfCk hck
    exact tBind (tLogEv ⟨hkdf.2, hpk⟩) fun _ _ =>
      tLogSkipped s pk rIdx src hpk (kdfCk ck).1 (n + 1) k hkdf.1

private theorem tLogMkStore (me : Participant) (s : SessionInfo) (dir : KeyDir)
    (seed pqSalt : DY.Bytes) (n : UInt32) (rIdx par : Nat) {st : TRState}
    (hst : StateStampsLt i S g ts st) :
    TracefulLt i S g ts (fun _ => True)
      (DY.Libsignal.TripleRatchet.logMessageKeyAndStore me s dir seed pqSalt n rIdx par st) :=
  tBind (tLogEv trivial) fun _ _ => tStore me hst

private def PendingDecryptOk (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts : Nat) (p : PendingDecrypt) : Prop :=
  StateStampsLt i S g ts p.st ∧ ChainStampsLt i S g ts p.c ∧ ChainStampsLt i S g ts p.c' ∧
  StampsLt i S g ts p.spqr' ∧ StampsLt i S g ts p.plaintext ∧ StampsLt i S g ts p.msg.ratchetKey

private theorem tDecryptInMem {st0 : TRState} {msg : TRSignalMsg} {pqIdx : Nat}
    {spqrMsgIdx : UInt32} (hst0 : StateStampsLt i S g ts st0)
    (hmsg : TRSignalMsgStampsLt i S g ts msg) :
    TracefulLt i S g ts (fun p => PendingDecryptOk i S g ts p ∧ p.st.sid = st0.sid)
      (DY.Libsignal.TripleRatchet.decryptInMemory st0 msg pqIdx spqrMsgIdx) := by
  unfold DY.Libsignal.TripleRatchet.decryptInMemory
  refine tBind (tEnsureChain hst0 hmsg.2.2.1) fun ⟨st, c, _⟩ ⟨hst, hc, hsid⟩ => ?_
  dsimp only; split
  · next _ _ hcm =>
    obtain ⟨_, hc'⟩ := stampsLt_consumeMessageKey hc hcm; split
    · next _ _ hspqr =>
      obtain ⟨hspqr', hkey⟩ := stampsLt_spqrRecv hst.2.2.2.2.2.1 hmsg.2.2.2.2 hspqr
      exact tBind (tSend hkey) fun _ _ => tBind (tRecv pqIdx) fun _ _ =>
        tBind (tVerifyDec hmsg) fun _ hm => tPure ⟨⟨hst, hc, hc', hspqr', hm, hmsg.2.2.1⟩, hsid⟩
    · exact tFail
  · exact tFail

private theorem tLogRatchet (p : PendingDecrypt) (me : Participant) :
    TracefulLt i S g ts (fun _ => True) (p.logRatchet me) := by
  unfold PendingDecrypt.logRatchet; split
  · exact tBind (tLogEv trivial) fun _ _ => tLogEv trivial
  · exact tPure trivial

private theorem tCommit {p : PendingDecrypt} (hp : PendingDecryptOk i S g ts p)
    (me : Participant) (par : Option Nat := none) :
    TracefulLt i S g ts (fun _ => True) (p.commit me par) := by
  unfold PendingDecrypt.commit
  have htail : ∀ idx, TracefulLt i S g ts (fun _ => True) (do
      DY.Libsignal.TripleRatchet.logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx
        idx p.c.chainKey p.c.index (p.msg.counter.toNat - p.c.index.toNat)
      DY.ProtocolEvent.logEvent
        (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
      DY.Libsignal.TripleRatchet.logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed
        p.pqSalt p.msg.counter p.c.rIdx idx
        { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }) := fun _ =>
    tBind (tLogSkipped _ _ _ _ hp.2.2.2.2.2 _ _ _ hp.2.1.2) fun _ _ =>
    tBind (tLogEv hp.2.2.2.2.1) fun _ _ =>
    tLogMkStore me _ .receiver _ _ _ _ _ (stateStampsLt_setRecvChain hp.1 hp.2.2.1 hp.2.2.2.1)
  cases par with
  | some idx => exact htail idx
  | none => exact tBind tLen fun _ _ => htail _

private theorem stampsLt_pqxdhKdf_ikm {dh1 dh2 dh3 : DY.Bytes} {dh4 : Option DY.Bytes} {ss : DY.Bytes}
    (h1 : StampsLt i S g ts dh1) (h2 : StampsLt i S g ts dh2) (h3 : StampsLt i S g ts dh3)
    (h4 : ∀ x, dh4 = some x → StampsLt i S g ts x) (hss : StampsLt i S g ts ss) :
    let keys := pqxdhKdf (pqxdhIkm dh1 dh2 dh3 dh4 ss)
    StampsLt i S g ts keys.rk ∧ StampsLt i S g ts keys.ck ∧ StampsLt i S g ts keys.pqr := by
  have hikm : StampsLt i S g ts (pqxdhIkm dh1 dh2 dh3 dh4 ss) := by
    refine stampsLt_concat (stampsLt_literalToBytes i S g ts _)
      (stampsLt_concat h1 (stampsLt_concat h2 (stampsLt_concat h3 ?_)))
    cases dh4 with | none => exact hss | some d => exact stampsLt_concat (h4 d rfl) hss
  have hprk : StampsLt i S g ts (hmac zeroSalt (pqxdhIkm dh1 dh2 dh3 dh4 ss)) :=
    stampsLt_hmac (stampsLt_literalToBytes i S g ts _) hikm
  have hinfo : StampsLt i S g ts pqxdhLabel := stampsLt_literalToBytes i S g ts _
  exact ⟨stampsLt_hkdfBlock1 hprk hinfo, stampsLt_hkdfBlock2 hprk hinfo,
    stampsLt_hkdfBlock3 hprk hinfo⟩

theorem stampsLt_bobAgreement {ikB spkSk pqsk : DY.Bytes} {opkSk : Option DY.Bytes}
    {ikAPk ek ct : DY.Bytes} {keys : HandshakeKeys}
    (hikB : StampsLt i S g ts ikB) (hspkSk : StampsLt i S g ts spkSk)
    (hpqsk : StampsLt i S g ts pqsk) (hopkSk : ∀ o, opkSk = some o → StampsLt i S g ts o)
    (hikA : StampsLt i S g ts ikAPk) (hek : StampsLt i S g ts ek) (hct : StampsLt i S g ts ct)
    (hba : bobAgreement ikB spkSk pqsk opkSk ikAPk ek ct = some keys) :
    StampsLt i S g ts keys.rk ∧ StampsLt i S g ts keys.ck ∧ StampsLt i S g ts keys.pqr := by
  have hdh4 : ∀ x, (opkSk.map fun o => agree ek o) = some x → StampsLt i S g ts x := fun _ hx => by
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact stampsLt_dh (stampsLt_x25519Key hek) (hopkSk o ho)
  have h1 := stampsLt_dh (stampsLt_x25519Key hikA) hspkSk
  have h2 := stampsLt_dh (stampsLt_x25519Key hek) hikB
  have h3 := stampsLt_dh (stampsLt_x25519Key hek) hspkSk
  rcases hdec : DY.PQKem.kemDecap pqsk ct with _ | ss
  · simp only [bobAgreement, DY.Libsignal.PQXDH.errToOption, hdec, Option.getD_none,
      Option.pure_def, Option.some.injEq] at hba; subst hba
    exact stampsLt_pqxdhKdf_ikm h1 h2 h3 hdh4 (stampsLt_kemRejKey hpqsk hct)
  · simp only [bobAgreement, DY.Libsignal.PQXDH.errToOption, hdec, Option.getD_some,
      Option.pure_def, Option.some.injEq] at hba; subst hba
    exact stampsLt_pqxdhKdf_ikm h1 h2 h3 hdh4 (stampsLt_kemDecap hdec hct)

theorem TracefulLt.aliceHandshake (a b : Participant) (idStateIdx regIdxB : Nat)
    (h : BundleHandles) :
    TracefulLt i S g ts (AliceHandshakeOk i S g ts)
      (DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB h) := by
  unfold DY.Libsignal.PQXDH.aliceHandshake
  refine tBind (tGetKey a idStateIdx .identity) fun ikA hikA =>
    tBind (tLookupId b regIdxB) fun ⟨ikB, _⟩ hkv =>
    tBind (tRecv h.spk) fun spk hspk => tBind (tRecv h.spkSig) fun _ _ =>
    tBind (tRecv h.pqpk) fun pqpk hpqpk => tBind (tRecv h.pqpkSig) fun _ _ =>
    tBind (tGuard _) fun _ _ => tBind (tGuard _) fun _ _ => ?_
  extract_lets jp
  have hcont : ∀ opk, (∀ o, opk = some o → StampsLt i S g ts o) →
      TracefulLt i S g ts (AliceHandshakeOk i S g ts) (jp opk) := fun opk hopk =>
    tBind (TracefulLt.genRand 32) fun ek hek => tBind (tGuard _) fun _ _ =>
    tBind (tGuard _) fun _ _ => tBind (TracefulLt.genRand 32) fun entropy hent => by
      obtain ⟨hct, hss⟩ := stampsLt_kemEncap hpqpk hent
      have hdh4 : ∀ x, (opk.map (agree · ek)) = some x → StampsLt i S g ts x := fun _ hx => by
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hx
        exact stampsLt_dh (stampsLt_x25519Key (hopk o ho)) hek
      obtain ⟨hrk, hck, hpqr⟩ := stampsLt_pqxdhKdf_ikm
        (stampsLt_dh (stampsLt_x25519Key hspk) hikA) (stampsLt_dh (stampsLt_x25519Key hkv.1) hek)
        (stampsLt_dh (stampsLt_x25519Key hspk) hek) hdh4 hss
      exact tPure ⟨stampsLt_dhPk hikA, hkv.1, hspk, hpqpk, hopk, stampsLt_dhPk hek,
        hct, hrk, hck, hpqr⟩
  cases h.opk with
  | none =>
    exact tBind (tPure (Q := fun opk =>
      ∀ o, opk = some o → StampsLt i S g ts o) fun _ h => by cases h) hcont
  | some idx =>
    exact tBind (tRecv idx) fun _ ho =>
      tBind (tPure (Q := fun opk =>
        ∀ o, opk = some o → StampsLt i S g ts o) fun _ h => Option.some.inj h ▸ ho) hcont

theorem TracefulLt.bobHandshake (b a : Participant) (h : BobKeyHandles)
    (regIdxA ekIdx ctIdx : Nat) :
    TracefulLt i S g ts (BobHandshakeOk i S g ts)
      (DY.Libsignal.PQXDH.bobHandshake b a h regIdxA ekIdx ctIdx) := by
  unfold DY.Libsignal.PQXDH.bobHandshake
  refine tBind (tGetKey b h.ik .identity) fun ikB hikB =>
    tBind (tGetKey b h.spk .signedPrekey) fun spkSk hspkSk =>
    tBind (tGetKey b h.pqspk .pqPrekey) fun pqsk hpqsk => ?_
  extract_lets jp
  have hcont : ∀ opkSk, (∀ o, opkSk = some o → StampsLt i S g ts o) →
      TracefulLt i S g ts (BobHandshakeOk i S g ts) (jp opkSk) := fun opkSk hopk =>
    tBind (tLookupId a regIdxA) fun ⟨ikA, _⟩ hkv =>
    tBind (tRecv ekIdx) fun ek hek => tBind (tRecv ctIdx) fun ct hct =>
    tBind (tGuard _) fun _ _ => by
      split
      · next _ hba =>
        obtain ⟨hrk, hck, hpqr⟩ := stampsLt_bobAgreement hikB hspkSk hpqsk hopk hkv.1 hek hct hba
        exact tPure ⟨hkv.1, stampsLt_dhPk hikB, hspkSk, hrk, hck, hpqr, hek⟩
      · exact tFail
  cases h.opk with
  | none =>
    exact tBind (tPure (Q := fun opkSk =>
      ∀ o, opkSk = some o → StampsLt i S g ts o) fun _ h => by cases h) hcont
  | some idx =>
    exact tBind (tGetKey b idx .oneTimePrekey) fun _ ho =>
      tBind (tPure (Q := fun opkSk =>
        ∀ o, opkSk = some o → StampsLt i S g ts o) fun _ h => Option.some.inj h ▸ ho) hcont

/-! ## Reachability preservation -/

private theorem traceEntriesLt_step (input : reachability.Input) (tr : ExecTrace)
    (hpre : reachability.PreCond input tr)
    (hlen : (((reachability.step input).snd).run tr).2.val.length ≤ ts)
    (htr : TraceEntriesLt i S g ts tr) :
    TraceEntriesLt i S g ts (((reachability.step input).snd).run tr).2.val := by
  have htrSt := tGetLocal (i := i) (S := S) (g := g) (ts := ts) (St := TRState)
    (fun _ h _ _ => traceEntriesLt_at?_st h)
  have hser : ∀ {pk}, StampsLt i S g ts pk → StampsLt i S g ts (serializedIk pk) :=
    fun hpk => stampsLt_concat (stampsLt_literalToBytes i S g ts _) hpk
  have hcomp : ∀ (p : Participant) (idx : Nat) (k : KeyKind) (ev : DY.Bytes → PQXDHEvent),
      (∀ sk, PQEventStampsLt i S g ts (ev sk)) →
      TracefulLt i S g ts (fun _ => True)
        (do let sk ← DY.Libsignal.PQXDH.getKey p idx k; DY.ProtocolEvent.logEvent (ev sk);
            Network.sendMessage sk) := fun p idx k ev hev =>
    tBind (tGetKey p idx k) fun sk hk => tBind (tLogPQ (hev sk)) fun _ _ => tSend hk
  have hgenPrekey : ∀ (b : Participant) (idH sz : Nat) (k : KeyKind) (pkOf : DY.Bytes → DY.Bytes)
      (pref : ByteArray) (ev : DY.Bytes → PQXDHEvent),
      (∀ sk, StampsLt i S g ts sk → StampsLt i S g ts (pkOf sk)) →
      (∀ sk, PQEventStampsLt i S g ts (ev sk)) →
      TracefulLt i S g ts (fun _ => True) (do
        let ikSk ← DY.Libsignal.PQXDH.getKey b idH .identity
        let sk ← DY.Random.genRand sz
        let nonce ← DY.Random.genRand 64
        let pk := pkOf sk
        let sig := DY.Signature.sign ikSk nonce (DY.Concat.concat (DY.Literal.literalToBytes pref) pk)
        DY.ProtocolEvent.logEvent (ev pk)
        let h ← PersistentLocalState.storeLocalState b ({ kind := k, sk := sk } : PQXDHState)
        let _ ← Network.sendMessage pk
        let _ ← Network.sendMessage sig
        Pure.pure h) := fun b idH sz _ pkOf _ _ hpk hev =>
    tBind (tGetKey b idH .identity) fun _ hik =>
    tBind (TracefulLt.genRand sz) fun sk hsk =>
    tBind (TracefulLt.genRand 64) fun _ hn =>
    tBind (tLogPQ (hev (pkOf sk))) fun _ _ =>
    tBind (tStorePQ b hsk) fun _ _ =>
    tBind (tSend (hpk sk hsk)) fun _ _ =>
    tBind (tSend (stampsLt_sign hik hn
      (stampsLt_concat (stampsLt_literalToBytes i S g ts _) (hpk sk hsk)))) fun _ _ => tPure trivial
  rcases input with ⟨⟨k, hk⟩, inp⟩
  have step : ∀ {α : Type} (x : Traceful α),
      (x.run tr).2.val.length ≤ ts → TracefulLt i S g ts (fun _ => True) x →
      TraceEntriesLt i S g ts (x.run tr).2.val := fun _ hl hx => (hx tr hl htr).1
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k'
  · exact step _ hlen (tSend (traceEntriesLt_knows htr hpre))
  · refine step (DY.Libsignal.PQXDH.registerIdentity inp) hlen ?_
    unfold DY.Libsignal.PQXDH.registerIdentity
    exact tBind (tReq _) fun _ _ => tBind (TracefulLt.genRand 32) fun _ hik =>
      tBind (tLogPQ ⟨stampsLt_dhPk hik, stampsLt_vk hik⟩) fun _ _ =>
      tBind (tSend (stampsLt_dhPk hik)) fun _ _ =>
      tBind (tSend (stampsLt_vk hik)) fun _ _ => tStorePQ inp hik
  · rcases inp with ⟨p, skIdx⟩
    refine step (DY.Libsignal.PQXDH.registerCorruptIdentity p skIdx) hlen ?_
    unfold DY.Libsignal.PQXDH.registerCorruptIdentity
    exact tBind (tReq _) fun _ _ => tBind (tRecv skIdx) fun _ hik =>
      tBind (tLogPQ ⟨stampsLt_dhPk hik, stampsLt_vk hik⟩) fun _ _ => tLogPQ trivial
  · rcases inp with ⟨b, idH⟩
    exact step _ hlen (hgenPrekey b idH 32 .signedPrekey DY.DiffieHellman.dhPk _ _
      (fun _ => stampsLt_dhPk) fun _ => trivial)
  · rcases inp with ⟨b, idH⟩
    exact step _ hlen (hgenPrekey b idH 64 .pqPrekey DY.PQKem.kemPk _ _
      (fun _ => stampsLt_kemPk) fun _ => trivial)
  · refine step (DY.Libsignal.PQXDH.genOneTimePrekey inp) hlen ?_
    unfold DY.Libsignal.PQXDH.genOneTimePrekey
    exact tBind (TracefulLt.genRand 32) fun _ hopk => tBind (tLogPQ trivial) fun _ _ =>
      tBind (tStorePQ inp hopk) fun _ _ => tBind (tSend (stampsLt_dhPk hopk)) fun _ _ => tPure trivial
  · rcases inp with ⟨a, b, idH, regB, bh⟩
    refine step (DY.Libsignal.Composed.aliceStart a b idH regB bh) hlen ?_
    unfold DY.Libsignal.Composed.aliceStart
    refine tBind (TracefulLt.aliceHandshake a b idH regB bh) fun o ho =>
      tBind (TracefulLt.genRand 32) fun dhsA hdhsA => ?_
    rcases ho with ⟨hikA, hikB, hspk, _, _, hek, hct, hrk, hck, hpqr⟩
    have hc := stampsLt_createChain hrk hspk hdhsA
    exact tBind (tSend hek) fun _ _ => tBind (tSend hct) fun _ _ =>
      tBind tLen fun _ _ => tBind (tLogPQ trivial) fun _ _ =>
      tBind (tLogEv trivial) fun _ _ =>
      tBind (tLogC (stampsLt_concat (stampsLt_dhPk hdhsA) hrk)) fun _ _ =>
      tStore a ⟨hser hikA, hser hikB, hc.1, hdhsA, hc.2,
        stampsLt_spqrInit hpqr (stampsLt_spqrParams i S g ts .a2b),
        fun _ hm => by rcases List.mem_singleton.mp hm with rfl; exact ⟨hspk, hck⟩⟩
  · rcases inp with ⟨b, a, kh, regA, mh, pqIdx, spqrMsgIdx⟩
    refine step (DY.Libsignal.Composed.bobStart b a kh regA mh pqIdx spqrMsgIdx) hlen ?_
    unfold DY.Libsignal.Composed.bobStart
    refine tBind (TracefulLt.bobHandshake b a kh regA mh.ek mh.ct) fun o ho =>
      tBind (TracefulLt.receiveSignalMsg mh.msg) fun msg hmsg => ?_
    rcases ho with ⟨hikA, hikB, hspkSk, hrk, hck, hpqr, hek⟩
    have hst0 : StateStampsLt i S g ts
        (DY.Libsignal.TripleRatchet.initBobState a (serializedIk o.ikB) (serializedIk o.ikA)
          o.spkSk msg.ratchetKey o.keys.rk o.keys.ck o.keys.pqr) :=
      ⟨hser hikB, hser hikA, hrk, hspkSk, hck,
       stampsLt_spqrInit hpqr (stampsLt_spqrParams i S g ts .b2a), fun _ h => nomatch h⟩
    refine tBind (tDecryptInMem hst0 hmsg) fun p ⟨hp, hsid⟩ => ?_
    extract_lets jp
    have htail : TracefulLt i S g ts (fun _ => True) (jp ()) :=
      tBind tLen fun _ _ => tBind (tLogPQ hek) fun _ _ =>
      tBind (tLogRatchet p b) fun _ _ =>
      tBind (tLogC (by change StampsLt i S g ts p.st.sid; rw [hsid]
                       exact stampsLt_concat (stampsLt_x25519Key hmsg.2.2.1) hrk)) fun _ _ =>
      tCommit hp b
    cases o.opk with
    | none => exact htail
    | some _ => exact tBind (tReq _) fun _ _ => tBind (tLogPQ trivial) fun _ _ => htail
  · rcases inp with ⟨me, stH, coinsLen, pqIdx⟩
    refine step (DY.Libsignal.TripleRatchet.messageEncrypt me stH coinsLen pqIdx) hlen ?_
    unfold DY.Libsignal.TripleRatchet.messageEncrypt
    refine tBind (htrSt me stH) fun st hst => tBind (tGuard _) fun _ _ =>
      tBind (TracefulLt.genRand 32) fun _ hm => tBind (TracefulLt.genRand coinsLen) fun _ hc => ?_
    have hspqr := stampsLt_spqrSend hst.2.2.2.2.2.1 hc
    refine tBind (tSend hspqr.2.1) fun _ _ => tBind (tRecv pqIdx) fun _ hpqSalt =>
      tBind (tLogEv trivial) fun _ _ => ?_
    have hck := stampsLt_kdfCk hst.2.2.2.2.1
    have hkeys := stampsLt_trMsgKeys hpqSalt hck.2
    have hwire := stampsLt_trHonestWireMsg (stampsLt_dhPk hst.2.2.2.1) st.ns st.pn
      (stampsLt_symEnc hkeys.1 hkeys.2.2 hm) hspqr.2.2
    exact tBind (tLogMkStore me _ .sender _ _ _ _ _
        ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hck.1, hspqr.1, hst.2.2.2.2.2.2⟩)
      fun _ _ => tSend (stampsLt_concat hwire (stampsLt_computeMac hkeys.2.1 hst.1 hst.2.1 hwire))
  · rcases inp with ⟨me, stH⟩
    refine step (DY.Libsignal.TripleRatchet.messageEncryptAbort me stH) hlen ?_
    unfold DY.Libsignal.TripleRatchet.messageEncryptAbort
    exact tBind (htrSt me stH) fun _ _ => tBind (TracefulLt.genRand 32) fun _ _ => tFail
  · rcases inp with ⟨me, stH, msgH, pqIdx, spqrMsgIdx⟩
    refine step (DY.Libsignal.TripleRatchet.messageDecrypt me stH msgH pqIdx spqrMsgIdx) hlen ?_
    unfold DY.Libsignal.TripleRatchet.messageDecrypt
    exact tBind (htrSt me stH) fun _ hst₀ => tBind (TracefulLt.receiveSignalMsg msgH) fun _ hmsg =>
      tBind (tDecryptInMem hst₀ hmsg) fun p ⟨hp, _⟩ =>
      tBind (tLogRatchet p me) fun _ _ => tCommit hp me (some stH)
  · rcases inp with ⟨me, stH, msgH, evH, pqIdx, spqrMsgIdx⟩
    refine step (DY.Libsignal.TripleRatchet.messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx)
      hlen ?_
    unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
    refine tBind (htrSt me stH) fun _ hst => tBind (TracefulLt.receiveSignalMsg msgH) fun _ hmsg =>
      tBind (tGetEntry (fun _ h _ _ => traceEntriesLt_at?_tr h) evH) fun _ _ => ?_
    split
    · refine tBind (tGuard _) fun _ _ => tBind (tGuardTr _) fun _ _ => ?_
      split
      · next _ _ hspqr =>
        obtain ⟨hspqr', hkey⟩ := stampsLt_spqrRecv hst.2.2.2.2.2.1 hmsg.2.2.2.2 hspqr
        exact tBind (tSend hkey) fun _ _ => tBind (tRecv pqIdx) fun _ _ =>
          tBind (tVerifyDec hmsg) fun _ hm => tBind (tLogEv trivial) fun _ _ =>
          tBind (tLogEv hm) fun _ _ => tLogMkStore me _ .receiver _ _ _ _ _
            ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hspqr', hst.2.2.2.2.2.2⟩
      · exact tFail
    · exact tFail
  · rcases inp with ⟨me, stH, comp⟩
    refine step (DY.Libsignal.TripleRatchet.exposeKey me stH comp) hlen ?_
    unfold DY.Libsignal.TripleRatchet.exposeKey
    refine tBind (htrSt me stH) fun _ hst => ?_
    cases comp with
    | rk => exact tBind (tLogEv trivial) fun _ _ => tSend hst.2.2.1
    | dhs => exact tBind (tLogEv trivial) fun _ _ => tSend hst.2.2.2.1
    | cks => exact tBind (tLogEv trivial) fun _ _ => tSend hst.2.2.2.2.1
    | ckr _ =>
      dsimp only; split
      · next c hf =>
        exact tBind (tLogEv trivial) fun _ _ =>
          tSend (hst.2.2.2.2.2.2 c (List.mem_of_find?_eq_some hf)).2
      · exact tFail
  · rcases inp with ⟨me, stH⟩
    refine step (DY.Libsignal.TripleRatchet.exposeSpqr me stH) hlen ?_
    unfold DY.Libsignal.TripleRatchet.exposeSpqr
    exact tBind (htrSt me stH) fun _ hst =>
      tBind (tLogEv hst.2.2.2.2.2.1) fun _ _ => tSend hst.2.2.2.2.2.1
  · refine step (DY.Libsignal.TripleRatchet.exposeSkipped inp) hlen ?_
    unfold DY.Libsignal.TripleRatchet.exposeSkipped
    refine tBind (tGetEntry (fun _ h _ _ => traceEntriesLt_at?_tr h) inp) fun _ he => ?_
    split
    · next _ _ _ _ _ _ heq =>
      rw [heq] at he
      exact tBind (tGuardTr _) fun _ _ => tBind (tLogEv he.1) fun _ _ => tSend he.1
    · exact tFail
  · rcases inp with ⟨p, stateIdx⟩
    exact step _ hlen (hcomp p stateIdx .identity _ fun _ => trivial)
  · rcases inp with ⟨b, stateIdx⟩
    exact step _ hlen (hcomp b stateIdx .signedPrekey _ fun _ => trivial)
  · rcases inp with ⟨b, stateIdx⟩
    exact step _ hlen (hcomp b stateIdx .pqPrekey _ fun _ => trivial)
  · rcases inp with ⟨b, stateIdx⟩
    refine step (DY.Libsignal.PQXDH.compromiseOPK b stateIdx) hlen ?_
    unfold DY.Libsignal.PQXDH.compromiseOPK
    exact tBind (tGetKey b stateIdx .oneTimePrekey) fun _ hk =>
      tBind (tReq _) fun _ _ => tBind (tLogPQ trivial) fun _ _ => tSend hk
  · refine step DY.Libsignal.PQXDH.breakDH hlen ?_
    unfold DY.Libsignal.PQXDH.breakDH; exact tLogPQ trivial
  · refine step DY.Libsignal.PQXDH.breakKEM hlen ?_
    unfold DY.Libsignal.PQXDH.breakKEM; exact tLogPQ trivial
  · refine step (DY.Libsignal.PQXDH.invertDH inp) hlen ?_
    unfold DY.Libsignal.PQXDH.invertDH
    refine tBind (tReq _) fun _ _ => tBind (tRecv inp) fun pk hpk => ?_
    rcases hdh : extractDhSecretKey (DY.X25519.normalizeX25519Key pk) with _ | sk
    · exact tFail
    · have hk := stampsLt_x25519Key hpk; rw [dhSkOf_eq_some hdh] at hk
      exact tSend ((stampsLt_dhPk_pack i S g ts ⟨sk⟩).mp hk)
  · refine step (DY.Libsignal.PQXDH.invertKEM inp) hlen ?_
    unfold DY.Libsignal.PQXDH.invertKEM
    refine tBind (tReq _) fun _ _ => tBind (tRecv inp) fun pk hpk =>
      tBind (Q₁ := StampsLt i S g ts) ?_ fun _ hsk => tSend hsk
    intro _ _ htr'
    dsimp [liftM, monadLift, MonadLift.monadLift]; simp only [Traceful.run_mk]
    exact ⟨htr', fun sk h => by
      rw [kemPkInvert_eq_some h] at hpk; exact (stampsLt_kemPk_pack i S g ts ⟨sk⟩).mp hpk⟩
  · omega

end TracefulLtLemmas

/-- Every entry of a reachable trace of length `≤ ts` has random timestamps `< ts`. -/
theorem traceEntriesLt_of_reachable (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) {tr : ExecTrace} (hreach : tr.Reachable reachability)
    (hlen : tr.length ≤ ts) : TraceEntriesLt i S g ts tr := by
  induction hreach with
  | Base => exact traceEntriesLt_nil i S g ts
  | @Step tr₀ input hpre _ ih =>
    have hle := DY.Trace.length_le _ _ (((reachability.step input).snd).run tr₀).2.property
    exact traceEntriesLt_step input tr₀ hpre hlen (ih (Nat.le_trans hle hlen))

end Symbolic.Swarm.CREF.TR.FreshSigma
