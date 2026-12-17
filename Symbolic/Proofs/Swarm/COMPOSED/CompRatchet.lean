/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Security.Model
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Actions.ProtocolEvent
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.DyWP.ComposedWP
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.Compress.CompPres

/-!
# Composed Session-Origin and Receiver-Chain Lineage Invariant

Defines `CompSessionOriginInv`, tracking PQXDH handshake origins, stored `TRState` ratchet indices,
and receiver-chain lineage across transitions of `DY.Libsignal.Composed`, and proves
`compSessionOriginInv_reachable`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.COMPOSED.CompRatchet

open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.TripleRatchet (SessionInfo KeyComponent RecvChain createChain kdfCk
  findRecvChain setRecvChain consumeMessageKey maxReceiverChains TRState TREvent TRSignalMsg
  messageEncrypt messageDecrypt messageDecryptSkipped exposeKey exposeSpqr exposeSkipped)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent HandshakeKeys HandshakeKeysAt BundleHandles
  BobKeyHandles PreKeyMsgHandles pqxdhKdf getKey)
open DY.Libsignal.TripleRatchet.Cheval (StateStoredAt)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Security
open Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.Proofs.Swarm.COMPOSED.CompStep
open Symbolic.Proofs.Swarm.Compress.CompPres (NonDonePQPres)

/-! ## `HandshakeKeysAt` Helpers -/

theorem handshakeKeysAt_mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {doneIdx : Nat}
    {keys : HandshakeKeys} (h : HandshakeKeysAt tr doneIdx keys) :
    HandshakeKeysAt tr' doneIdx keys := by
  rcases h with ⟨a, b, ikA, ikB, spk, pqpk, opk, ⟨ek, ct, hev⟩ | ⟨ek, ct, hev⟩⟩
  · exact ⟨a, b, ikA, ikB, spk, pqpk, opk, .inl ⟨ek, ct, eventLoggedAt_mono hle hev⟩⟩
  · exact ⟨a, b, ikA, ikB, spk, pqpk, opk, .inr ⟨ek, ct, eventLoggedAt_mono hle hev⟩⟩

theorem handshakeKeysAt_append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHEntry) = none)
    {doneIdx : Nat} {keys : HandshakeKeys} (h : HandshakeKeysAt (tr.append e) doneIdx keys) :
    HandshakeKeysAt tr doneIdx keys :=
  Symbolic.Proofs.DyWP.ComposedWP.handshakeKeysAt_append_other hnone h

theorem handshakeKeysAt_append_done {tr : ExecTrace} {ev : PQXDHEvent}
    {doneIdx : Nat} {keys : HandshakeKeys} (h : HandshakeKeysAt (tr.append (PQEvE ev)) doneIdx keys) :
    HandshakeKeysAt tr doneIdx keys ∨
    (doneIdx = tr.length ∧
      ((∃ a b ikA ikB spk pqpk opk ek ct, ev = .AliceDone a b ikA ikB spk pqpk opk ek ct keys) ∨
       (∃ b a ikB ikA spk pqpk opk ek ct, ev = .BobDone b a ikB ikA spk pqpk opk ek ct keys))) :=
  Symbolic.Proofs.DyWP.ComposedWP.handshakeKeysAt_append_done h

theorem handshakeKeysAt_append_nonDone {tr : ExecTrace} {ev : PQXDHEvent}
    (hne : ∀ a b ikA ikB spk pqpk opk ek ct keys,
      ev ≠ .AliceDone a b ikA ikB spk pqpk opk ek ct keys ∧
      ev ≠ .BobDone a b ikA ikB spk pqpk opk ek ct keys)
    {doneIdx : Nat} {keys : HandshakeKeys} (h : HandshakeKeysAt (tr.append (PQEvE ev)) doneIdx keys) :
    HandshakeKeysAt tr doneIdx keys :=
  Symbolic.Proofs.DyWP.ComposedWP.handshakeKeysAt_append_nonDone hne h

theorem Preserves.getKey {Inv : ExecTrace → Prop} (p : Participant) (stateIdx : Nat)
    (kind : DY.Libsignal.PQXDH.KeyKind) : Preserves Inv (getKey p stateIdx kind) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_getKey p stateIdx kind


/-! ## Session Origin, Receiver-Chain Lineage, and `CompSessionOriginInv` -/

/-- Session `s` on `tr` was started by a PQXDH handshake at `doneIdx`. -/
@[expose] def CompSessionOrigin (tr : ExecTrace) (s : SessionInfo) : Prop :=
  ∃ doneIdx keys, tr.EventLogged (ComposedEvent.HandshakeSession s doneIdx) ∧
    HandshakeKeysAt tr doneIdx keys

theorem CompSessionOrigin.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {s : SessionInfo}
    (h : CompSessionOrigin tr s) : CompSessionOrigin tr' s :=
  let ⟨doneIdx, keys, hsess, hhk⟩ := h
  ⟨doneIdx, keys, eventLogged_mono hle hsess, handshakeKeysAt_mono hle hhk⟩

/-- Receiver chain `(pk, i)` of session `s` is held by some stored snapshot of `s.me` on `tr`. -/
def ChainHeldOnTrace (tr : ExecTrace) (s : SessionInfo) (pk : Bytes) (i : Nat) : Prop :=
  1 ≤ i ∧ ∃ st j, StateStoredAt s.me st j tr ∧ st.sessionInfo s.me = s ∧
    ∃ c ∈ st.recv, c.ratchetKey = pk ∧ c.rIdx = i

theorem ChainHeldOnTrace.mono {tr tr' : ExecTrace} (hle : tr ≤ tr')
    {s : SessionInfo} {pk : Bytes} {i : Nat} (h : ChainHeldOnTrace tr s pk i) :
    ChainHeldOnTrace tr' s pk i :=
  let ⟨hi, st, j, hst, hs, c, hc, hpk, hr⟩ := h
  ⟨hi, st, j, trStateStoredAt_mono hle hst, hs, c, hc, hpk, hr⟩

/-- Reachable-trace invariant bundling PQXDH KDF shape, stored `TRState` `rIdx ≥ 1` and session
origins, `ExposedRK` root-key structure, `HonestDH` randomness, `SkippedKeyStored` receiver chains,
and `MessageKey` session origins. -/
structure CompSessionOriginInv (tr : ExecTrace) : Prop where
  handshakeKdf : ∀ doneIdx keys, HandshakeKeysAt tr doneIdx keys → ∃ ikm, keys = pqxdhKdf ikm
  storedOK : ∀ p st j, StateStoredAt p st j tr →
    1 ≤ st.rIdx ∧ (∃ r₀ p₀ s₀, st.rk = (createChain r₀ p₀ s₀).1) ∧
    CompSessionOrigin tr (st.sessionInfo p) ∧ (∀ c ∈ st.recv, 1 ≤ c.rIdx)
  exposedRK : ∀ s rk r, tr.EventLogged (TREvent.ExposedRK s rk r) →
    1 ≤ r ∧ ∃ r₀ p₀ s₀, rk = (createChain r₀ p₀ s₀).1
  honestDH : ∀ s dhs rIdx, tr.EventLogged (TREvent.HonestDH s dhs rIdx) →
    ∃ t < tr.length, dhs = mkRand t 32
  skippedOK : ∀ s pk n seed i src, tr.EventLogged (TREvent.SkippedKeyStored s pk n seed i src) →
    ChainHeldOnTrace tr s pk i ∧ CompSessionOrigin tr s
  mkSession : ∀ s dir seed pqSalt n i par,
    tr.EventLogged (TREvent.MessageKey s dir seed pqSalt n i par) → CompSessionOrigin tr s

theorem CompSessionOriginInv.nil : CompSessionOriginInv Trace.nil where
  handshakeKdf _ _ h := by
    rcases h with ⟨_, _, _, _, _, _, _, ⟨_, _, hev⟩ | ⟨_, _, hev⟩⟩ <;>
      exact absurd (Trace.EventLoggedAt_implies_i_le_length _ _ _ hev) (DY.Trace.nil_length_not_lt _)
  storedOK _ _ j hst :=
    absurd ((Trace.at?_eq_some (Trace.nil : ExecTrace) j _).mp hst).1 (DY.Trace.nil_length_not_lt j)
  exposedRK _ _ _ h := by
    rcases h with ⟨j, hev⟩
    exact absurd (Trace.EventLoggedAt_implies_i_le_length _ j _ hev) (DY.Trace.nil_length_not_lt j)
  honestDH _ _ _ h := by
    rcases h with ⟨j, hev⟩
    exact absurd (Trace.EventLoggedAt_implies_i_le_length _ j _ hev) (DY.Trace.nil_length_not_lt j)
  skippedOK _ _ _ _ _ _ h := by
    rcases h with ⟨j, hev⟩
    exact absurd (Trace.EventLoggedAt_implies_i_le_length _ j _ hev) (DY.Trace.nil_length_not_lt j)
  mkSession _ _ _ _ _ _ _ h := by
    rcases h with ⟨j, hev⟩
    exact absurd (Trace.EventLoggedAt_implies_i_le_length _ j _ hev) (DY.Trace.nil_length_not_lt j)

private theorem CompSessionOriginInv.of_le {tr tr' : ExecTrace} (hle : tr ≤ tr')
    (h : CompSessionOriginInv tr)
    (hhk : ∀ doneIdx keys, HandshakeKeysAt tr' doneIdx keys →
      HandshakeKeysAt tr doneIdx keys ∨ ∃ ikm, keys = pqxdhKdf ikm)
    (hst : ∀ p st j, StateStoredAt p st j tr' → StateStoredAt p st j tr ∨
      (1 ≤ st.rIdx ∧ (∃ r₀ p₀ s₀, st.rk = (createChain r₀ p₀ s₀).1) ∧
       CompSessionOrigin tr' (st.sessionInfo p) ∧ (∀ c ∈ st.recv, 1 ≤ c.rIdx)))
    (hrk : ∀ s rk r, tr'.EventLogged (TREvent.ExposedRK s rk r) →
      tr.EventLogged (TREvent.ExposedRK s rk r) ∨ (1 ≤ r ∧ ∃ r₀ p₀ s₀, rk = (createChain r₀ p₀ s₀).1))
    (hdh : ∀ s dhs rIdx, tr'.EventLogged (TREvent.HonestDH s dhs rIdx) →
      tr.EventLogged (TREvent.HonestDH s dhs rIdx) ∨ ∃ t < tr'.length, dhs = mkRand t 32)
    (hsk : ∀ s pk n seed i src, tr'.EventLogged (TREvent.SkippedKeyStored s pk n seed i src) →
      tr.EventLogged (TREvent.SkippedKeyStored s pk n seed i src) ∨
      (ChainHeldOnTrace tr' s pk i ∧ CompSessionOrigin tr' s))
    (hmk : ∀ s dir seed pqSalt n i par,
      tr'.EventLogged (TREvent.MessageKey s dir seed pqSalt n i par) →
      tr.EventLogged (TREvent.MessageKey s dir seed pqSalt n i par) ∨ CompSessionOrigin tr' s) :
    CompSessionOriginInv tr' := by
  have hlen := Trace.length_le tr tr' hle
  refine ⟨fun d k h' => (hhk d k h').elim (h.handshakeKdf d k) id,
    fun p st j h' => (hst p st j h').elim
      (fun h0 => let ⟨h1, h2, h3, h4⟩ := h.storedOK p st j h0; ⟨h1, h2, h3.mono hle, h4⟩) id,
    fun s rk r h' => (hrk s rk r h').elim (h.exposedRK s rk r) id,
    fun s d r h' => (hdh s d r h').elim
      (fun h0 => let ⟨t, ht, hd⟩ := h.honestDH s d r h0; ⟨t, by omega, hd⟩) id,
    fun s pk n seed i src h' => (hsk s pk n seed i src h').elim
      (fun h0 => let ⟨hc, hs⟩ := h.skippedOK s pk n seed i src h0; ⟨hc.mono hle, hs.mono hle⟩) id,
    fun s dir seed pq n i par h' => (hmk s dir seed pq n i par h').elim
      (fun h0 => (h.mkSession s dir seed pq n i par h0).mono hle) id⟩

theorem CompSessionOriginInv.append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (hnone_pq : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHEntry) = none := by rfl)
    (hnone_tr : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none := by rfl)
    (hnone_st : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none := by rfl)
    (h : CompSessionOriginInv tr) : CompSessionOriginInv (tr.append e) :=
  h.of_le (by dy_le)
    (fun _ _ hhk => .inl (handshakeKeysAt_append_other hnone_pq hhk))
    (fun _ _ _ hst => .inl (trStateStoredAt_append_other hnone_st hst))
    (fun _ _ _ h' => .inl ((eventLogged_append_other_iff hnone_tr).mp h'))
    (fun _ _ _ h' => .inl ((eventLogged_append_other_iff hnone_tr).mp h'))
    (fun _ _ _ _ _ _ h' => .inl ((eventLogged_append_other_iff hnone_tr).mp h'))
    (fun _ _ _ _ _ _ _ h' => .inl ((eventLogged_append_other_iff hnone_tr).mp h'))

private theorem CompSessionOriginInv.append_pqx_done {tr : ExecTrace} {ev : PQXDHEvent}
    (hdone : ∀ doneIdx keys, HandshakeKeysAt (tr.append (PQEvE ev)) doneIdx keys →
      HandshakeKeysAt tr doneIdx keys ∨ ∃ ikm, keys = pqxdhKdf ikm)
    (h : CompSessionOriginInv tr) : CompSessionOriginInv (tr.append (PQEvE ev)) :=
  h.of_le (by dy_le) hdone
    (fun _ _ _ hst => .inl (trStateStoredAt_append_other rfl hst))
    (fun _ _ _ h' => .inl ((eventLogged_append_other_iff rfl).mp h'))
    (fun _ _ _ h' => .inl ((eventLogged_append_other_iff rfl).mp h'))
    (fun _ _ _ _ _ _ h' => .inl ((eventLogged_append_other_iff rfl).mp h'))
    (fun _ _ _ _ _ _ _ h' => .inl ((eventLogged_append_other_iff rfl).mp h'))


theorem CompSessionOriginInv.append_trEv {tr : ExecTrace} {ev : TREvent}
    (hrk : ∀ s rk r, ev = .ExposedRK s rk r → 1 ≤ r ∧ ∃ r₀ p₀ s₀, rk = (createChain r₀ p₀ s₀).1 := by intro _ _ _ h; cases h)
    (hdh : ∀ s dhs rIdx, ev = .HonestDH s dhs rIdx → ∃ t < tr.length, dhs = mkRand t 32 := by intro _ _ _ h; cases h)
    (hsk : ∀ s pk n seed i src, ev = .SkippedKeyStored s pk n seed i src →
      ChainHeldOnTrace tr s pk i ∧ CompSessionOrigin tr s := by intro _ _ _ _ _ _ h; cases h)
    (hmk : ∀ s dir seed pqSalt n i par, ev = .MessageKey s dir seed pqSalt n i par →
      CompSessionOrigin tr s := by intro _ _ _ _ _ _ _ h; cases h)
    (h : CompSessionOriginInv tr) : CompSessionOriginInv (tr.append (TREvE ev)) :=
  h.of_le (by dy_le)
    (fun _ _ hhk => .inl (handshakeKeysAt_append_other rfl hhk))
    (fun _ _ _ hst => .inl (trStateStoredAt_append_other rfl hst))
    (fun s rk r h' => ((eventLogged_append_same_iff (tr := tr)).mp h').imp id (hrk s rk r))
    (fun s d r h' => ((eventLogged_append_same_iff (tr := tr)).mp h').imp id fun heq =>
      let ⟨t, ht, hd⟩ := hdh s d r heq
      ⟨t, Nat.lt_of_lt_of_le ht (Trace.length_le _ _ (by dy_le)), hd⟩)
    (fun s pk n seed i src h' => ((eventLogged_append_same_iff (tr := tr)).mp h').imp id fun heq =>
      let ⟨hc, hs⟩ := hsk s pk n seed i src heq; ⟨hc.mono (by dy_le), hs.mono (by dy_le)⟩)
    (fun s dir seed pq n i par h' => ((eventLogged_append_same_iff (tr := tr)).mp h').imp id fun heq =>
      (hmk s dir seed pq n i par heq).mono (by dy_le))

theorem CompSessionOriginInv.append_tr_inert {tr : ExecTrace} {ev : TREvent}
    (hne_rk : ∀ s rk r, ev ≠ .ExposedRK s rk r := by intro _ _ _ h; cases h)
    (hne_dh : ∀ s dhs rIdx, ev ≠ .HonestDH s dhs rIdx := by intro _ _ _ h; cases h)
    (hne_sk : ∀ s pk n seed i src, ev ≠ .SkippedKeyStored s pk n seed i src := by intro _ _ _ _ _ _ h; cases h)
    (hne_mk : ∀ s dir seed pqSalt n i par, ev ≠ .MessageKey s dir seed pqSalt n i par := by intro _ _ _ _ _ _ _ h; cases h)
    (h : CompSessionOriginInv tr) : CompSessionOriginInv (tr.append (TREvE ev)) :=
  h.append_trEv (fun s rk r he => absurd he (hne_rk s rk r))
    (fun s dhs r he => absurd he (hne_dh s dhs r))
    (fun s pk n seed i src he => absurd he (hne_sk s pk n seed i src))
    (fun s dir seed pqSalt n i par he => absurd he (hne_mk s dir seed pqSalt n i par))

theorem CompSessionOriginInv.append_exposedRK {tr : ExecTrace} {s₀ : SessionInfo} {rk₀ : Bytes}
    {r₀ : Nat} (hrk₀ : 1 ≤ r₀ ∧ ∃ a b c, rk₀ = (createChain a b c).1) (h : CompSessionOriginInv tr) :
    CompSessionOriginInv (tr.append (TREvE (.ExposedRK s₀ rk₀ r₀))) :=
  h.append_trEv (hrk := fun _ _ _ he => by cases he; exact hrk₀)

theorem CompSessionOriginInv.append_storeTR {tr : ExecTrace} {p₀ : Participant} {st₀ : TRState}
    (hrIdx : 1 ≤ st₀.rIdx) (hrk : ∃ r₀ p₀ s₀, st₀.rk = (createChain r₀ p₀ s₀).1)
    (hsess : CompSessionOrigin tr (st₀.sessionInfo p₀)) (hrecv : ∀ c ∈ st₀.recv, 1 ≤ c.rIdx)
    (h : CompSessionOriginInv tr) : CompSessionOriginInv (tr.append (TRStE p₀ st₀)) :=
  h.of_le (by dy_le)
    (fun _ _ hhk => .inl (handshakeKeysAt_append_other rfl hhk))
    (fun _ _ _ hst => (trStateStoredAt_append_same hst).elim (fun ⟨_, h0⟩ => .inl h0)
      fun ⟨_, h1, h2⟩ => by subst h1 h2; exact .inr ⟨hrIdx, hrk, hsess.mono (by dy_le), hrecv⟩)
    (fun _ _ _ h' => .inl ((eventLogged_append_other_iff rfl).mp h'))
    (fun _ _ _ h' => .inl ((eventLogged_append_other_iff rfl).mp h'))
    (fun _ _ _ _ _ _ h' => .inl ((eventLogged_append_other_iff rfl).mp h'))
    (fun _ _ _ _ _ _ _ h' => .inl ((eventLogged_append_other_iff rfl).mp h'))

/-! ## Transition Preservation Helpers -/

private theorem mem_drop_append_singleton {α : Type} :
    ∀ (L : List α) (c : α) (k : Nat), k ≤ L.length → c ∈ (L ++ [c]).drop k
  | [], c, 0, _ => List.mem_singleton_self c
  | [], _, _ + 1, hk => by simp at hk
  | a :: L, c, 0, _ => List.mem_cons_of_mem a (List.mem_append_right L (List.mem_singleton_self c))
  | _ :: L, c, k + 1, hk => mem_drop_append_singleton L c k (by simp at hk; omega)

private theorem consumeMessageKey_some {c c' : RecvChain} {counter : UInt32} {seed : Bytes}
    (h : consumeMessageKey c counter = some (seed, c')) :
    c'.ratchetKey = c.ratchetKey ∧ c'.rIdx = c.rIdx := by
  unfold DY.Libsignal.TripleRatchet.consumeMessageKey at h
  repeat (split at h; · cases h)
  cases h; exact ⟨rfl, rfl⟩

private theorem mem_setRecvChain {recv : List RecvChain} {c c' : RecvChain}
    (hc : c ∈ recv) (hpk : c'.ratchetKey = c.ratchetKey) : c' ∈ setRecvChain recv c' := by
  unfold DY.Libsignal.TripleRatchet.setRecvChain; rw [List.mem_map]; exact ⟨c, hc, by simp [hpk]⟩

private theorem pos_setRecvChain {recv : List RecvChain} {c' : RecvChain}
    (hrecv : ∀ c ∈ recv, 1 ≤ c.rIdx) (hc' : 1 ≤ c'.rIdx) :
    ∀ x ∈ setRecvChain recv c', 1 ≤ x.rIdx := fun x hx => by
  unfold DY.Libsignal.TripleRatchet.setRecvChain at hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; split; exact hc'; exact hrecv c hc

private structure OnlySkippedFor (s : SessionInfo) (pk : Bytes) (rIdx : Nat)
    (t t' : ExecTrace) : Prop where
  hle : t ≤ t'
  hhk : ∀ d k, HandshakeKeysAt t' d k → HandshakeKeysAt t d k
  hst : ∀ p st j, StateStoredAt p st j t' → StateStoredAt p st j t
  hrk : ∀ s' rk' r', t'.EventLogged (TREvent.ExposedRK s' rk' r') →
    t.EventLogged (TREvent.ExposedRK s' rk' r')
  hdh : ∀ s' d' r', t'.EventLogged (TREvent.HonestDH s' d' r') →
    t.EventLogged (TREvent.HonestDH s' d' r')
  hsk : ∀ s' pk' n' seed' r' src', t'.EventLogged (TREvent.SkippedKeyStored s' pk' n' seed' r' src') →
    t.EventLogged (TREvent.SkippedKeyStored s' pk' n' seed' r' src') ∨ (s' = s ∧ pk' = pk ∧ r' = rIdx)
  hmk : ∀ s' dir' seed' pq' n' r' par',
    t'.EventLogged (TREvent.MessageKey s' dir' seed' pq' n' r' par') →
    t.EventLogged (TREvent.MessageKey s' dir' seed' pq' n' r' par') ∨
      (s' = s ∧ dir' = .receiver ∧ r' = rIdx)

private theorem OnlySkippedFor.trans {s : SessionInfo} {pk : Bytes} {rIdx : Nat}
    {t t1 t2 : ExecTrace} (a : OnlySkippedFor s pk rIdx t t1) (b : OnlySkippedFor s pk rIdx t1 t2) :
    OnlySkippedFor s pk rIdx t t2 :=
  ⟨Trace.le_trans _ _ _ a.hle b.hle, fun d k h => a.hhk d k (b.hhk d k h),
   fun p st j h => a.hst p st j (b.hst p st j h), fun s' rk' r' h => a.hrk s' rk' r' (b.hrk s' rk' r' h),
   fun s' d' r' h => a.hdh s' d' r' (b.hdh s' d' r' h),
   fun s' pk' n' seed' r' src' h => (b.hsk s' pk' n' seed' r' src' h).elim (a.hsk s' pk' n' seed' r' src') .inr,
   fun s' dir' seed' pq' n' r' par' h =>
     (b.hmk s' dir' seed' pq' n' r' par' h).elim (a.hmk s' dir' seed' pq' n' r' par') .inr⟩

private theorem OnlySkippedFor.append_tr {s : SessionInfo} {pk : Bytes} {rIdx : Nat} (t : ExecTrace)
    (ev : TREvent)
    (hrk : ∀ s' rk' r', ev ≠ .ExposedRK s' rk' r' := by intro _ _ _ h; cases h)
    (hdh : ∀ s' d' r', ev ≠ .HonestDH s' d' r' := by intro _ _ _ h; cases h)
    (hsk : ∀ s' pk' n' seed' r' src',
      ev = .SkippedKeyStored s' pk' n' seed' r' src' → s' = s ∧ pk' = pk ∧ r' = rIdx := by
        intro _ _ _ _ _ _ h; cases h)
    (hmk : ∀ s' dir' seed' pq' n' r' par', ev = .MessageKey s' dir' seed' pq' n' r' par' →
      s' = s ∧ dir' = .receiver ∧ r' = rIdx := by intro _ _ _ _ _ _ _ h; cases h) :
    OnlySkippedFor s pk rIdx t (t.append (TREvE ev)) :=
  ⟨by dy_le, fun _ _ => handshakeKeysAt_append_other rfl, fun _ _ _ => trStateStoredAt_append_other rfl,
   fun s' rk' r' h => ((eventLogged_append_same_iff (tr := t)).mp h).elim id (fun he => absurd he (hrk s' rk' r')),
   fun s' d' r' h => ((eventLogged_append_same_iff (tr := t)).mp h).elim id (fun he => absurd he (hdh s' d' r')),
   fun s' pk' n' seed' r' src' h => ((eventLogged_append_same_iff (tr := t)).mp h).imp id (hsk s' pk' n' seed' r' src'),
   fun s' dir' seed' pq' n' r' par' h =>
     ((eventLogged_append_same_iff (tr := t)).mp h).imp id (hmk s' dir' seed' pq' n' r' par')⟩

private theorem CompSessionOriginInv.decryptTail (me : Participant) (srcIdx : Nat)
    (st : TRState) (msg : TRSignalMsg) (c c' : RecvChain) (seed pqSalt m spqr' : Bytes)
    (hcons : consumeMessageKey c msg.counter = some (seed, c'))
    (hc_mem : c ∈ st.recv) (hc_pk : c.ratchetKey = msg.ratchetKey) (hc_pos : 1 ≤ c.rIdx)
    (hpos_st : ∀ x ∈ st.recv, 1 ≤ x.rIdx) (hst_rIdx : 1 ≤ st.rIdx)
    (hst_rk : ∃ r₀ p₀ s₀, st.rk = (createChain r₀ p₀ s₀).1) (tr5 : ExecTrace)
    (hInv5 : CompSessionOriginInv tr5) (hsess5 : CompSessionOrigin tr5 (st.sessionInfo me)) :
    CompSessionOriginInv ((decryptTailAct me srcIdx st msg c c' seed pqSalt m spqr').run tr5).2.val :=
  step_decryptTail (P := OnlySkippedFor (st.sessionInfo me) msg.ratchetKey c.rIdx tr5)
    me srcIdx st msg c c' seed pqSalt m spqr' hcons
    ⟨Trace.le_refl tr5, fun _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h,
      fun _ _ _ h => h, fun _ _ _ _ _ _ h => .inl h, fun _ _ _ _ _ _ _ h => .inl h⟩
    (fun t' _ _ _ _ _ hos => hos.trans (OnlySkippedFor.append_tr t' _
      (hsk := fun _ _ _ _ _ _ h => by injection h with h1 h2 _ _ h3 _; exact ⟨h1.symm, h2.symm, h3.symm⟩)))
    fun tr6 _ _ hos6 => by
      obtain ⟨hc'_pk, hc'_rIdx⟩ := consumeMessageKey_some hcons
      let tr8 := (tr6.append (TREvE (.Received me st.peer msg.ratchetKey msg.counter m))).append
        (TREvE (.MessageKey (st.sessionInfo me) .receiver seed pqSalt msg.counter c.rIdx srcIdx))
      let stOut : TRState := { st with recv := setRecvChain st.recv c', spqr := spqr' }
      have hos8 : OnlySkippedFor (st.sessionInfo me) msg.ratchetKey c.rIdx tr5 tr8 :=
        (hos6.trans (OnlySkippedFor.append_tr tr6 _)).trans (OnlySkippedFor.append_tr _ _
          (hmk := fun _ _ _ _ _ _ _ h => by injection h with h1 h2 _ _ _ h4 _; exact ⟨h1.symm, h2.symm, h4.symm⟩))
      have hle : tr5 ≤ tr8.append (TRStE me stOut) := Trace.le_trans _ _ _ hos8.hle (by dy_le)
      have hsess' := hsess5.mono hle
      have hheld : ChainHeldOnTrace (tr8.append (TRStE me stOut)) (st.sessionInfo me) msg.ratchetKey c.rIdx :=
        ⟨hc_pos, stOut, tr8.length, at?_append_here tr8 (TRStE me stOut), rfl,
          c', mem_setRecvChain hc_mem hc'_pk, hc'_pk.trans hc_pk, hc'_rIdx⟩
      exact hInv5.of_le hle
        (fun d k h => .inl (hos8.hhk d k (handshakeKeysAt_append_other rfl h)))
        (fun p st' j h => (trStateStoredAt_append_same h).elim (fun ⟨_, h0⟩ => .inl (hos8.hst p st' j h0))
          fun ⟨_, h1, h2⟩ => by
            subst h1 h2; exact .inr ⟨hst_rIdx, hst_rk, hsess', pos_setRecvChain hpos_st (hc'_rIdx ▸ hc_pos)⟩)
        (fun s' rk' r' h => .inl (hos8.hrk s' rk' r' ((eventLogged_append_other_iff rfl).mp h)))
        (fun s' d' r' h => .inl (hos8.hdh s' d' r' ((eventLogged_append_other_iff rfl).mp h)))
        (fun s' pk' n' seed' r' src' h => (hos8.hsk s' pk' n' seed' r' src'
          ((eventLogged_append_other_iff rfl).mp h)).imp id fun ⟨h1, h2, h3⟩ => by subst h1 h2 h3; exact ⟨hheld, hsess'⟩)
        (fun s' dir' seed' pq' n' r' par' h => (hos8.hmk s' dir' seed' pq' n' r' par'
          ((eventLogged_append_other_iff rfl).mp h)).imp id fun ⟨h1, _, _⟩ => by subst h1; exact hsess')

/-! ## Preservation Across Ratchet Transitions -/

theorem CompSessionOriginInv.preserves_aliceStart
    (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles) :
    Preserves CompSessionOriginInv (aliceStart a b idStateIdx regIdxB bh) := fun tr hInv =>
  step_aliceStart a b idStateIdx regIdxB bh hInv hInv.append_other
    fun ikA ikB _ spk _ pqpk _ opk _ _ _ _ _ _ _ _ _ _ _ _ => by
      let o := aliceOut tr ikA ikB spk pqpk opk
      let tr2 := (tr.append (RndE 32)).append (RndE 32); let dhsA := mkRand tr2.length 32
      let tr5 := ((tr2.append (RndE 32)).append (NetE o.ek)).append (NetE o.ct)
      let evDone := PQXDHEvent.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys
      let tr6 := tr5.append (PQEvE evDone)
      let stA := aliceInitSt b o dhsA
      have hInv6 : CompSessionOriginInv tr6 :=
        ((((hInv.append_other.append_other.append_other).append_other).append_other)).append_pqx_done
          fun _ _ hhk => (handshakeKeysAt_append_done hhk).elim .inl fun ⟨_, hor⟩ => hor.elim
            (fun ⟨_, _, _, _, _, _, _, _, _, hEq⟩ => by
              dsimp [evDone] at hEq; injection hEq with _ _ _ _ _ _ _ _ _ hk; exact .inr ⟨_, hk.symm⟩)
            (fun ⟨_, _, _, _, _, _, _, _, _, hEq⟩ => by dsimp [evDone] at hEq; nomatch hEq)
      have hhk6 : HandshakeKeysAt tr6 tr5.length o.keys :=
        ⟨a, b, o.ikA, o.ikB, o.spk, o.pqpk, o.opk, .inl ⟨o.ek, o.ct, eventLoggedAt_here tr5 evDone⟩⟩
      have hsess8 : CompSessionOrigin ((tr6.append (TREvE (.InitSession a b (dhPk dhsA) o.spk))).append
          (CEvE (.HandshakeSession (stA.sessionInfo a) tr5.length))) (stA.sessionInfo a) :=
        ⟨tr5.length, o.keys, eventLogged_here _ _, handshakeKeysAt_mono (by dy_le) hhk6⟩
      exact (hInv6.append_tr_inert (ev := .InitSession a b (dhPk dhsA) o.spk)).append_other.append_storeTR
        (Nat.le_refl 1) ⟨_, _, _, rfl⟩ hsess8
        (fun _ hc => by rw [List.mem_singleton] at hc; subst hc; exact Nat.le_refl 1)

theorem CompSessionOriginInv.preserves_bobStart
    (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat) (mh : PreKeyMsgHandles)
    (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    Preserves CompSessionOriginInv (bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) := fun tr hInv =>
  step_bobStart b a kh regIdxA mh pqIdx spqrMsgIdx hInv hInv.append_other
    (fun _ _ _ _ _ => hInv.append_other.append_other)
    (fun _ _ _ _ _ _ _ => hInv.append_other.append_other.append_pqx_done fun _ _ hhk =>
      .inl (handshakeKeysAt_append_nonDone (fun _ _ _ _ _ _ _ _ _ _ => ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩) hhk))
    fun ikB spkSk pqsk opkSk ikA _ ek ct _ keys msg _ seed c' spqr' _ pqSalt m t4
      _ _ _ _ _ _ _ _ hagree _ _ _ _ hcons _ _ _ _ hle34 hInv4 _ => by
      have hkdf : ∃ ikm, keys = pqxdhKdf ikm :=
        ⟨_, Symbolic.Swarm.COMPOSED.CompTermAlgebra.bobAgreement_eq_some_iff.mp hagree⟩
      let dhs' := mkRand tr.length 32
      let c := bobRecvChain keys msg.ratchetKey spkSk
      let st := bobRatchetSt a ikB ikA keys spkSk msg.ratchetKey dhs'
      let evDone := PQXDHEvent.BobDone b a (dhPk ikB) ikA (dhPk spkSk) (PQKem.kemPk pqsk)
        (opkSk.map dhPk) ek ct keys
      let t5 := t4.append (PQEvE evDone)
      let t6 := t5.append (TREvE (.DHRatchet b a msg.ratchetKey (dhPk dhs')))
      let t7 := t6.append (TREvE (.HonestDH (st.sessionInfo b) dhs' 0))
      let t8 := t7.append (CEvE (.HandshakeSession (st.sessionInfo b) t4.length))
      have hInv5 : CompSessionOriginInv t5 := hInv4.append_pqx_done fun _ _ hhk =>
        (handshakeKeysAt_append_done hhk).elim .inl fun ⟨_, hor⟩ => hor.elim
          (fun ⟨_, _, _, _, _, _, _, _, _, hEq⟩ => by dsimp [evDone] at hEq; nomatch hEq)
          (fun ⟨_, _, _, _, _, _, _, _, _, hEq⟩ => by
            dsimp [evDone] at hEq; injection hEq with _ _ _ _ _ _ _ _ _ hk; subst hk; exact .inr hkdf)
      have hlen_t6 : tr.length < t6.length := Nat.lt_of_lt_of_le
        (show tr.length < (tr.append (RndE 32)).length by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])
        (Trace.length_le _ _ (Trace.le_trans _ _ _ (by dy_le) (Trace.le_trans _ _ _ hle34 (by dy_le))))
      have hInv8 : CompSessionOriginInv t8 :=
        ((hInv5.append_tr_inert (ev := .DHRatchet b a msg.ratchetKey (dhPk dhs'))).append_trEv
          (hdh := fun _ _ _ he => by cases he; exact ⟨tr.length, hlen_t6, rfl⟩)).append_other
      have hhk5 : HandshakeKeysAt t5 t4.length keys :=
        ⟨a, b, ikA, dhPk ikB, dhPk spkSk, PQKem.kemPk pqsk, opkSk.map dhPk,
          .inr ⟨ek, ct, eventLoggedAt_here t4 evDone⟩⟩
      have hsess8 : CompSessionOrigin t8 (st.sessionInfo b) :=
        ⟨t4.length, keys, eventLogged_here t7 _, handshakeKeysAt_mono (by dy_le) hhk5⟩
      exact CompSessionOriginInv.decryptTail b _ st msg c c' seed pqSalt m spqr' hcons
        (List.mem_singleton_self _) rfl (by dsimp [c, bobRecvChain]; omega)
        (fun _ hx => by rw [List.mem_singleton] at hx; subst hx; dsimp [c, bobRecvChain]; omega)
        (by dsimp [st, bobRatchetSt]; omega) ⟨_, _, _, rfl⟩ t8 hInv8 hsess8

theorem CompSessionOriginInv.preserves_messageEncrypt (me : Participant) (stH coinsLen pqIdx : Nat) :
    Preserves CompSessionOriginInv (messageEncrypt me stH coinsLen pqIdx) := fun tr₀ hInv₀ =>
  step_messageEncrypt me stH coinsLen pqIdx hInv₀
    (fun _ _ _ => hInv₀.append_other.append_other.append_other)
    fun st _ hst₀ _ _ _ => by
      obtain ⟨hrIdx, hrk, hsess₀, hpos⟩ := hInv₀.storedOK me st stH hst₀
      refine CompSessionOriginInv.append_other (h := CompSessionOriginInv.append_storeTR hrIdx hrk
        (hsess₀.mono (by dy_le)) hpos ?_)
      refine CompSessionOriginInv.append_trEv
        (hmk := fun _ _ _ _ _ _ _ he => by cases he; exact hsess₀.mono (by dy_le)) (h := ?_)
      exact hInv₀.append_other.append_other.append_other.append_tr_inert

theorem CompSessionOriginInv.preserves_messageDecrypt
    (me : Participant) (stH msgH pqIdx : Nat) (spqrMsgIdx : UInt32) :
    Preserves CompSessionOriginInv (messageDecrypt me stH msgH pqIdx spqrMsgIdx) := fun tr₀ hInv₀ =>
  step_messageDecrypt me stH msgH pqIdx spqrMsgIdx hInv₀ hInv₀.append_other
    (fun t _ _ _ _ ht _ => by
      rcases ht with rfl | rfl
      · exact hInv₀.append_other
      · exact hInv₀.append_other.append_other)
    (fun st₀ msg _ c c' seed spqr' _ pqSalt m hst₀ _ _ _ hfind hcons _ _ _ _ => by
      obtain ⟨hrIdx₀, hrk₀, hsess₀, hpos₀⟩ := hInv₀.storedOK me st₀ stH hst₀
      have hmem := List.mem_of_find?_eq_some hfind
      have hpk : c.ratchetKey = msg.ratchetKey := by simpa using List.find?_some hfind
      exact CompSessionOriginInv.decryptTail me stH st₀ msg c c' seed pqSalt m spqr' hcons
        hmem hpk (hpos₀ c hmem) hpos₀ hrIdx₀ hrk₀ _ hInv₀.append_other (hsess₀.mono (by dy_le)))
    (fun st₀ msg _ c' seed spqr' key pqSalt m hst₀ _ _ _ _ _ hcons _ _ _ _ => by
      obtain ⟨hrIdx₀, _, hsess₀, hpos₀⟩ := hInv₀.storedOK me st₀ stH hst₀
      let dhs' := mkRand tr₀.length 32
      let c := nextRecvChain st₀ msg.ratchetKey
      let st := ratchetNextSt st₀ msg.ratchetKey dhs'
      have hInv3 : CompSessionOriginInv (((tr₀.append (RndE 32)).append (NetE key)).append
          (TREvE (.DHRatchet me st.peer msg.ratchetKey (dhPk dhs')))) :=
        hInv₀.append_other.append_other.append_tr_inert
      have htd3 : tr₀.length < (((tr₀.append (RndE 32)).append (NetE key)).append
          (TREvE (.DHRatchet me st.peer msg.ratchetKey (dhPk dhs')))).length :=
        Nat.lt_of_lt_of_le
          (show tr₀.length < (tr₀.append (RndE 32)).length by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])
          (Trace.length_le _ _ (by dy_le))
      have hmem : c ∈ st.recv :=
        mem_drop_append_singleton _ _ _ (by have hmax : 1 ≤ maxReceiverChains := by decide
                                            omega)
      have hpos_st : ∀ x ∈ st.recv, 1 ≤ x.rIdx := fun x hx => by
        rcases List.mem_append.mp (List.mem_of_mem_drop hx) with hx' | hx'
        · exact hpos₀ x hx'
        · rw [List.mem_singleton] at hx'; subst hx'; dsimp [c, nextRecvChain]; omega
      exact CompSessionOriginInv.decryptTail me stH st msg c c' seed pqSalt m spqr' hcons
        hmem rfl (by dsimp [c, nextRecvChain]; omega) hpos_st (by dsimp [st, ratchetNextSt]; omega)
        ⟨_, _, _, rfl⟩ _
        (hInv3.append_trEv (ev := .HonestDH (st.sessionInfo me) dhs' (st.rIdx - 2))
          (hdh := fun _ _ _ he => by cases he; exact ⟨tr₀.length, htd3, rfl⟩))
        (hsess₀.mono (by dy_le)))

theorem CompSessionOriginInv.preserves_messageDecryptSkipped
    (me : Participant) (stH msgH evH pqIdx : Nat) (spqrMsgIdx : UInt32) :
    Preserves CompSessionOriginInv (messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx) :=
  fun tr₀ hInv₀ =>
  step_messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx hInv₀ (fun _ _ _ _ _ => hInv₀.append_other)
    fun st _ _ s pk n _ _ _ _ key _ m hst₀ _ _ _ hev _ _ _ _ _ _ _ _ => by
      obtain ⟨hrIdx, hrk, hsess₀, hpos⟩ := hInv₀.storedOK me st stH hst₀
      obtain ⟨_, hsess_s⟩ := hInv₀.skippedOK s pk n _ _ _ ⟨evH, hev⟩
      refine CompSessionOriginInv.append_storeTR hrIdx hrk (hsess₀.mono (by dy_le)) hpos ?_
      refine CompSessionOriginInv.append_trEv
        (hmk := fun _ _ _ _ _ _ _ he => by cases he; exact hsess_s.mono (by dy_le)) (h := ?_)
      exact (hInv₀.append_other (e := NetE key)).append_tr_inert.append_tr_inert


theorem CompSessionOriginInv.preserves_exposeKey (me : Participant) (stH : Nat) (k : KeyComponent) :
    Preserves CompSessionOriginInv (exposeKey me stH k) := fun tr₀ hInv₀ =>
  step_exposeKey me stH k hInv₀
    (fun st hst =>
      let ⟨hrIdx, hrk, _, _⟩ := hInv₀.storedOK me st stH hst
      (hInv₀.append_exposedRK ⟨hrIdx, hrk⟩).append_other)
    (fun _ _ => hInv₀.append_tr_inert.append_other)
    (fun _ _ => hInv₀.append_tr_inert.append_other)
    (fun _ _ _ _ _ => hInv₀.append_tr_inert.append_other)

theorem CompSessionOriginInv.preserves_exposeSpqr (me : Participant) (stH : Nat) :
    Preserves CompSessionOriginInv (exposeSpqr me stH) := fun _ hInv₀ =>
  step_exposeSpqr me stH hInv₀ fun _ _ => hInv₀.append_tr_inert.append_other

theorem CompSessionOriginInv.preserves_exposeSkipped (evH : Nat) :
    Preserves CompSessionOriginInv (exposeSkipped evH) := fun _ hInv₀ =>
  step_exposeSkipped evH hInv₀ fun _ _ _ _ _ _ _ => hInv₀.append_tr_inert.append_other

/-- Every trace reachable under `Composed.reachability` satisfies `CompSessionOriginInv`. -/
theorem compSessionOriginInv_reachable {tr : ExecTrace}
    (hreach : tr.Reachable DY.Libsignal.Composed.reachability) : CompSessionOriginInv tr :=
  NonDonePQPres.reachable_induction_pqSt CompSessionOriginInv.nil
    { net := fun _ h => h.append_other, rnd := fun _ h => h.append_other
      pqEv := fun _ hne h => h.append_pqx_done fun _ _ hhk =>
        .inl (handshakeKeysAt_append_nonDone
          (fun _ _ _ _ _ _ _ _ _ _ => ⟨fun heq => by subst heq; exact hne,
            fun heq => by subst heq; exact hne⟩) hhk) }
    (fun _ _ h => h.append_other)
    CompSessionOriginInv.preserves_aliceStart CompSessionOriginInv.preserves_bobStart
    CompSessionOriginInv.preserves_messageEncrypt CompSessionOriginInv.preserves_messageDecrypt
    CompSessionOriginInv.preserves_messageDecryptSkipped CompSessionOriginInv.preserves_exposeKey
    CompSessionOriginInv.preserves_exposeSpqr CompSessionOriginInv.preserves_exposeSkipped hreach

end Symbolic.Swarm.COMPOSED.CompRatchet
