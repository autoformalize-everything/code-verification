/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyTR -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Initiate.InitOk35Pure -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
public import Symbolic.Proofs.Swarm.UA.Core.VariantDefs
public import Symbolic.Proofs.Swarm.UA.Defs
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
public import Symbolic.Proofs.Swarm.UA.Base
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredClassical -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PureCanon -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.ComposedWP
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.Compress.CompPres
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Pending Pre-Key Monotonicity and Transport

Establishes `HandshakeSessionValid` on reachable composed traces, proves monotonicity of
`pendingPreKey`, transports `AlicePendingKeysOn` and `AliceRecordPendingInSession` across
non-initiating steps, and establishes `AlicePendingKeysOn` immediately after `Step.aliceStart`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.PendingPreKey

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Bytes Participant ExecTrace Trace Traceful ExecTraceTypes TraceEntryHas)
open _root_.DY.Concat (concat)
open _root_.DY.DiffieHellman (dhPk)
open _root_.DY.PQKem (kemPk)
open _root_.DY.Random (genRand_eq_1)
open _root_.DY.Network (sendMessage_eq_1)
open _root_.DY.ProtocolEvent (logEvent logEvent_eq_1)
open _root_.DY.PersistentLocalState (LocalState getLocalState storeLocalState_eq_1)
open _root_.DY.PersistentGlobalState (storeGlobalState_eq_1)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (RunEvent EnvEvent CliEvent)
open _root_.DY.Libsignal.PQXDH (PQXDHEvent PQXDHState BundleHandles BobKeyHandles
  PreKeyMsgHandles AliceHandshakeOut)
open _root_.DY.Libsignal.TripleRatchet (TRState TREvent SessionInfo DRState isCurrentSnapshot
  traceLength logSkippedKeys logMessageKeyAndStore ensureReceiverChain setRecvChain)
open _root_.DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open _root_.DY.Libsignal.Composed (ComposedEvent reachability)
open _root_.DY.Libsignal.Composed.Refinement (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics
  Ghost Step VisEntry BundlePreKeyIds randTerm sessionHasDecrypted pendingPreKey runSteps runTrace
  StepsWF ModelRunWF stepBundleIds activeBundleIds MatchesEventsClassical MatchesEventsClassicalAt
  RunMatches EnvMatchesClassical parsePreKeyWire ecKey kyberKey gamma stepView bobVis
  PreKeyRecvOpkMatches)
open _root_.DY.Libsignal.Composed.Refinement.Cli (ReadCollisionCliClassical)
open CryptoGames.LibsignalSessionApi (Session PendingPreKey PendingKyberPreKey)
open Symbolic.Swarm.CREF (NewBobSinfo BkNew bks_getEventAt_of_le bks_lt_length_of_at?
  bks_lt_length_of_getEventAt bks_getLocalState_of_stored bks_stored_of_getLocalState
  isCurrentSnapshot_of_le_of_lt isCurrentSnapshot_false_of_later
  newBobSinfo_refl newBobSinfo_trans newBobSinfo_of_bkNew
  bkNew_refl bkNew_append_non_st bkNew_append_st_ne
  bkNew_messageEncrypt bkNew_messageEncryptAbort bkNew_messageDecrypt bkNew_messageDecryptSkipped
  iniAliceStartState iniAliceStartTr)
open Symbolic.Swarm.CREF.TR.Pure (slots_RecordCanonical_Q slots_NonEmptyV1Q)
open Symbolic.Swarm.COMPOSED.CompTrace (TRStEntry PQXDHEntry NetE RndE CEvE CEntry TREvE Preserves
  at?_le_some at?_append_of_lt at?_append_here at?_append_cases
  run_bind_fst run_bind_snd run_bind_assoc_snd run_pure_bind_snd
  bind_aliceHandshake_at bind_bobHandshake_at aliceOut NetMsgAt mkRand_inj)
open Symbolic.Swarm.COMPOSED.CompTermAlgebra (concat_inj dhPk_inj)
open Symbolic.Proofs.Swarm.COMPOSED.CompStep (aliceInitSt decryptTailAct step_decryptTail
  step_aliceStart step_bobStart step_messageEncrypt step_messageDecrypt step_messageDecryptSkipped)
open Symbolic.Proofs.Swarm.Compress.CompPres (QuietAppendPres SessionAppendPres)
open Symbolic.Proofs.Swarm.UA.Base (runTrace_append runSteps_append modelRunWF_of_append
  ghostWF_of_append activeBundleIds_append_of_no_init stepBundleIds_run_of_runMatches
  stepBundleIds_run_of_runRejected)
open Symbolic.Proofs.Swarm.UA.Defs (AlicePendingKeysOn AliceNotPendingOn
  AliceRecordPendingInSession UAMode EnvMatchesM MatchesEventsAtM MatchesEventsM ExplainsM
  ReadCollisionCliM)
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs (matchesEventsAtM_nil matchesEventsAtM_run1
  matchesEventsAtM_run0 matchesEventsAtM_env matchesEventsAtM_rec matchesEventsAtM_cases
  envMatchesM_to_full explainsM_iff readCollisionCliM_append)

attribute [local instance 2000]
  _root_.DY.Libsignal.Composed.instBytesFunctor_symbolic
  _root_.DY.Libsignal.Composed.instBytesLength_symbolic
  _root_.DY.Libsignal.Composed.instAttackerKnowledge_symbolic
  _root_.DY.Libsignal.Composed.instExecTraceTypes_symbolic
  _root_.DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic
  _root_.DY.Libsignal.Composed.instHasExecBytes
  _root_.DY.Libsignal.Composed.instHasExecEntryT
  _root_.DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  _root_.DY.Libsignal.Composed.instHasExecTrace
  _root_.DY.Libsignal.Composed.instHasSubF
  _root_.DY.Libsignal.Composed.instHasSubFAttackerKnowledge
  _root_.DY.Libsignal.Composed.instHasSubFLength
  _root_.DY.Libsignal.Composed.HasExecBytes.toPQXDHExecBytes
  _root_.DY.Libsignal.Composed.toTripleRatchet
  _root_.DY.Libsignal.Composed.toPQXDHSpqr

/-! ## Low-Level Trace Append Helpers -/

@[simp] private theorem length_append_entry {T : Type} [ExecTraceTypes.Has T]
    (tr : ExecTrace) (x : T) : (tr.append x).length = tr.length + 1 := by
  simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem at?_of_le_lt {E : Type} [ExecTraceTypes.Has E] {tr tr' : ExecTrace}
    (hle : tr ≤ tr') {i : Nat} (hi : i < tr.length) :
    (tr'.at? i : Option E) = (tr.at? i : Option E) := by
  have hi' := Nat.lt_of_lt_of_le hi (Trace.length_le tr tr' hle)
  simp only [Trace.at?, hi, hi', ↓reduceDIte]
  rw [← Trace.at_le tr tr' i hi hle]

private theorem at?_append_eq' {E F : Type} [ExecTraceTypes.Has E] [ExecTraceTypes.Has F]
    (tr : ExecTrace) (f : F) {i : Nat} (hi : i = tr.length) :
    ((tr.append f).at? i : Option E) =
      (TraceEntryHas.proj (TraceEntryHas.inj f : ExecTrace.Entry) : Option E) := by
  subst hi; exact Symbolic.Proofs.DyWP.ComposedWP.at?_append_self_proj tr f

private theorem getEventAt_eq_some_iff {Ev : Type}
    [ExecTraceTypes.Has (_root_.DY.ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {i : Nat} {ev : Ev} :
    tr.getEventAt Ev i = some ev ↔
      (tr.at? i : Option (_root_.DY.ProtocolEvent.ExecEntryT Ev)) = some ⟨ev⟩ := by
  rw [_root_.DY.Trace.getEventAt_eq_1]
  cases (tr.at? i : Option (_root_.DY.ProtocolEvent.ExecEntryT Ev)) with
  | none => simp
  | some e => cases e; simp

private theorem getEventAt_append_cases {Ev E : Type}
    [ExecTraceTypes.Has (_root_.DY.ProtocolEvent.ExecEntryT Ev)] [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E} {i : Nat} {ev : Ev}
    (h : (tr.append e).getEventAt Ev i = some ev) :
    (i < tr.length ∧ tr.getEventAt Ev i = some ev) ∨
    (i = tr.length ∧
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (_root_.DY.ProtocolEvent.ExecEntryT Ev)) = some ⟨ev⟩) := by
  rcases at?_append_cases (getEventAt_eq_some_iff.mp h) with ⟨hlt, h'⟩ | ⟨heq, hp⟩
  · exact Or.inl ⟨hlt, getEventAt_eq_some_iff.mpr h'⟩
  · exact Or.inr ⟨heq, hp⟩

/-! ## `HandshakeSessionValid` on Reachable Traces -/

/-- Reachable-trace invariant relating `HandshakeSession` events, initiator `TRState` snapshots,
and receiver `MessageKey` events. -/
structure HandshakeSessionValid (tr : ExecTrace) : Prop where
  hs : ∀ i s d, tr.getEventAt ComposedEvent i = some (.HandshakeSession s d) →
    d < i ∧
    (s.initiator = true → ∃ t rk, t < i ∧ s.sid = concat (dhPk (randTerm t 32)) rk) ∧
    (∀ a b ikA ikB spk pqpk opk ek ct keys,
      tr.getEventAt PQXDHEvent d = some (.AliceDone a b ikA ikB spk pqpk opk ek ct keys) →
      s.initiator = true ∧ s.me = a)
  stSid : ∀ i p st, (tr.at? i : Option TRStEntry) = some ⟨⟨p, st⟩⟩ →
    st.initiator = true → ∃ t rk, t < i ∧ st.sid = concat (dhPk (randTerm t 32)) rk
  mkRecv : ∀ m s seed salt n rIdx par,
    tr.getEventAt TREvent m = some (.MessageKey s .receiver seed salt n rIdx par) →
    (s.initiator = true → ∃ t rk, t < m ∧ s.sid = concat (dhPk (randTerm t 32)) rk) ∧
    (∃ st_m, (tr.at? (m + 1) : Option TRStEntry) = some ⟨⟨s.me, st_m⟩⟩ ∧ st_m.initiator = s.initiator)

theorem handshakeSessionValid_nil : HandshakeSessionValid Trace.nil := by
  refine ⟨fun i _ _ h => ?_, fun i _ _ h => ?_, fun m _ _ _ _ _ _ h => ?_⟩ <;>
    simp [_root_.DY.Trace.getEventAt_eq_1, Trace.at?, DY.Trace.nil_length_not_lt] at h

private theorem hsv_append {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} (e : E)
    (hC : ∀ s d,
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option CEntry) =
        some ⟨.HandshakeSession s d⟩ →
      d < tr.length ∧
      (s.initiator = true → ∃ t rk, t < tr.length ∧ s.sid = concat (dhPk (randTerm t 32)) rk) ∧
      (∀ a b ikA ikB spk pqpk opk ek ct keys,
        tr.getEventAt PQXDHEvent d = some (.AliceDone a b ikA ikB spk pqpk opk ek ct keys) →
        s.initiator = true ∧ s.me = a))
    (hSt : ∀ p st,
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) =
        some ⟨⟨p, st⟩⟩ →
      st.initiator = true → ∃ t rk, t < tr.length ∧ st.sid = concat (dhPk (randTerm t 32)) rk)
    (hTR : ∀ s seed salt n rIdx par,
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (_root_.DY.ProtocolEvent.ExecEntryT TREvent)) =
        some ⟨.MessageKey s .receiver seed salt n rIdx par⟩ → False)
    (h : HandshakeSessionValid tr) : HandshakeSessionValid (tr.append e) := by
  have hle := Trace.append_le tr e
  refine ⟨fun i s d hev => ?_, fun i p st hat hinit => ?_, fun m s seed salt n rIdx par hev => ?_⟩
  · rcases getEventAt_append_cases hev with ⟨hi, hev₀⟩ | ⟨rfl, hp⟩
    · obtain ⟨hd, hsid, had⟩ := h.hs i s d hev₀
      exact ⟨hd, hsid, fun a b ikA ikB spk pqpk opk ek ct keys hpev =>
        had a b ikA ikB spk pqpk opk ek ct keys
          (by rwa [bks_getEventAt_of_le PQXDHEvent hle (Nat.lt_trans hd hi)] at hpev)⟩
    · obtain ⟨hd, hsid, had⟩ := hC s d hp
      exact ⟨hd, hsid, fun a b ikA ikB spk pqpk opk ek ct keys hpev =>
        had a b ikA ikB spk pqpk opk ek ct keys
          (by rwa [bks_getEventAt_of_le PQXDHEvent hle hd] at hpev)⟩
  · rcases at?_append_cases hat with ⟨_, hat₀⟩ | ⟨rfl, hp⟩
    · exact h.stSid i p st hat₀ hinit
    · exact hSt p st hp hinit
  · rcases getEventAt_append_cases hev with ⟨_, hev₀⟩ | ⟨_, hp⟩
    · obtain ⟨hsid, st_m, hat_m, hinit_m⟩ := h.mkRecv m s seed salt n rIdx par hev₀
      exact ⟨hsid, st_m, at?_le_some hle hat_m, hinit_m⟩
    · exact (hTR s seed salt n rIdx par hp).elim

private theorem hsv_append_non_cEv {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} (e : E)
    (h : HandshakeSessionValid tr)
    (hC : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option CEntry) = none := by rfl)
    (hSt : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none := by rfl)
    (hTR : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (_root_.DY.ProtocolEvent.ExecEntryT TREvent)) = none := by rfl) :
    HandshakeSessionValid (tr.append e) :=
  hsv_append e (by simp [hC]) (by simp [hSt]) (by simp [hTR]) h

private theorem hsv_append_tr_nonRecvMK {tr : ExecTrace} (ev : TREvent)
    (hnot : ∀ s seed salt n rIdx par, ev ≠ .MessageKey s .receiver seed salt n rIdx par := by intros; exact nofun)
    (h : HandshakeSessionValid tr) : HandshakeSessionValid (tr.append (TREvE ev)) :=
  hsv_append (TREvE ev) (fun _ _ => nofun) (fun _ _ => nofun) (fun s seed salt n rIdx par hc => by
    change some (TREvE ev) = _ at hc; injection hc with h1; injection h1 with h2
    exact hnot s seed salt n rIdx par h2) h

private theorem hsv_append_storeTR {tr : ExecTrace} (p : Participant) (st : TRState)
    (hsid : st.initiator = true → ∃ t rk, t < tr.length ∧ st.sid = concat (dhPk (randTerm t 32)) rk)
    (h : HandshakeSessionValid tr) :
    HandshakeSessionValid (tr.append (⟨⟨p, st⟩⟩ : TRStEntry)) :=
  hsv_append (⟨⟨p, st⟩⟩ : TRStEntry) (fun _ _ => nofun) (fun q st' hc hi => by
    change some (⟨⟨p, st⟩⟩ : TRStEntry) = _ at hc; injection hc with h1; injection h1 with h2
    have hst : st' = st := congrArg LocalState.state h2.symm; exact hst ▸ hsid (hst ▸ hi))
    (fun _ _ _ _ _ _ => nofun) h

private theorem hsv_append_handshake {tr : ExecTrace} {s : SessionInfo} {d : Nat}
    (hd : d < tr.length)
    (hinit : s.initiator = true → ∃ t rk, t < tr.length ∧ s.sid = concat (dhPk (randTerm t 32)) rk)
    (had : ∀ a b ikA ikB spk pqpk opk ek ct keys,
      tr.getEventAt PQXDHEvent d = some (.AliceDone a b ikA ikB spk pqpk opk ek ct keys) →
      s.initiator = true ∧ s.me = a)
    (h : HandshakeSessionValid tr) :
    HandshakeSessionValid (tr.append (CEvE (.HandshakeSession s d))) :=
  hsv_append (CEvE (.HandshakeSession s d))
    (fun s' d' hc => by
      change some (CEvE (.HandshakeSession s d)) = _ at hc
      injection hc with h1; injection h1 with h2; cases h2; exact ⟨hd, hinit, had⟩)
    (fun _ _ => nofun) (fun _ _ _ _ _ _ => nofun) h

private theorem hsv_quiet : QuietAppendPres HandshakeSessionValid where
  net m h := hsv_append_non_cEv (NetE m) h
  rnd n h := hsv_append_non_cEv (RndE n) h
  pqEv ev _ h := hsv_append_non_cEv (⟨ev⟩ : PQXDHEntry) h
  pqSpk b pk h := hsv_append_non_cEv (⟨.SignedPrekeyPublished b pk⟩ : PQXDHEntry) h
  pqSt p st h := hsv_append_non_cEv
    (⟨⟨p, st⟩⟩ : _root_.DY.PersistentGlobalState.State.ExecEntryT (LocalState PQXDHState)) h
  trExpose ev hev h := hsv_append_tr_nonRecvMK ev (fun _ _ _ _ _ _ heq => by subst heq; exact hev) h

private theorem hsv_append_mkRecv_storeTR {tr : ExecTrace} (me : Participant) (s : SessionInfo)
    (seed salt : Bytes) (n : UInt32) (rIdx par : Nat) (st : TRState)
    (hs_me : s.me = me) (hst_init : st.initiator = s.initiator) (hst_sid : st.sid = s.sid)
    (hsid : s.initiator = true → ∃ t rk, t < tr.length ∧ s.sid = concat (dhPk (randTerm t 32)) rk)
    (h : HandshakeSessionValid tr) :
    HandshakeSessionValid
      ((tr.append (TREvE (.MessageKey s .receiver seed salt n rIdx par))).append
        (⟨⟨me, st⟩⟩ : TRStEntry)) := by
  set e1 : _root_.DY.ProtocolEvent.ExecEntryT TREvent := ⟨.MessageKey s .receiver seed salt n rIdx par⟩
  set tr1 := tr.append e1; set e2 : TRStEntry := ⟨⟨me, st⟩⟩
  have hle12 := Trace.le_trans _ _ _ (Trace.append_le tr e1) (Trace.append_le tr1 e2)
  refine ⟨fun i s' d hev => ?_, fun i p st' hat hi_init => ?_,
    fun m s' seed' salt' n' rIdx' par' hev => ?_⟩
  · rcases getEventAt_append_cases hev with ⟨_, h1⟩ | ⟨_, hp⟩
    · rcases getEventAt_append_cases h1 with ⟨hi, hev₀⟩ | ⟨_, hp⟩
      · obtain ⟨hd, hs_sid, had⟩ := h.hs i s' d hev₀
        exact ⟨hd, hs_sid, fun a b ikA ikB spk pqpk opk ek ct keys hpev =>
          had a b ikA ikB spk pqpk opk ek ct keys
            (by rwa [bks_getEventAt_of_le PQXDHEvent hle12 (Nat.lt_trans hd hi)] at hpev)⟩
      · cases hp
    · cases hp
  · rcases at?_append_cases hat with ⟨_, h1⟩ | ⟨rfl, hp⟩
    · rcases at?_append_cases h1 with ⟨_, hat₀⟩ | ⟨_, hp⟩
      · exact h.stSid i p st' hat₀ hi_init
      · cases hp
    · change some e2 = _ at hp; injection hp with h1; injection h1 with h2
      have hst_eq : st' = st := congrArg LocalState.state h2.symm; subst hst_eq
      obtain ⟨t, rk, htb, hseq⟩ := hsid (hst_init.symm.trans hi_init)
      exact ⟨t, rk, by simp [tr1]; omega, hst_sid.trans hseq⟩
  · rcases getEventAt_append_cases hev with ⟨_, h1⟩ | ⟨_, hp⟩
    · rcases getEventAt_append_cases h1 with ⟨_, hev₀⟩ | ⟨rfl, hp⟩
      · obtain ⟨hs_sid, st_m, hat_m, hinit_m⟩ := h.mkRecv m s' seed' salt' n' rIdx' par' hev₀
        exact ⟨hs_sid, st_m, at?_le_some hle12 hat_m, hinit_m⟩
      · change some e1 = _ at hp; injection hp with h2; injection h2 with h3; cases h3
        exact ⟨hsid, st,
          by rw [hs_me, show tr.length + 1 = tr1.length by simp [tr1]]; exact at?_append_here tr1 e2,
          hst_init⟩
    · cases hp

private theorem hsv_bob_logHS {t₂ t' : ExecTrace} {e : PQXDHEntry} {s : SessionInfo}
    (he : ∀ a b i1 i2 s1 p1 o1 e1 c1 k1, e.ev ≠ .AliceDone a b i1 i2 s1 p1 o1 e1 c1 k1)
    (hle : t₂.append e ≤ t') (hinit : s.initiator = false) (ht' : HandshakeSessionValid t') :
    HandshakeSessionValid (t'.append (CEvE (.HandshakeSession s t₂.length))) :=
  hsv_append_handshake (Nat.lt_of_lt_of_le (by simp) (Trace.length_le _ _ hle))
    (fun hi => by rw [hinit] at hi; cases hi)
    (fun _ _ _ _ _ _ _ _ _ _ hpev => by
      rw [bks_getEventAt_of_le PQXDHEvent hle (by simp)] at hpev
      have h1 := getEventAt_eq_some_iff.mp hpev
      rw [at?_append_here] at h1; injection h1 with h2
      exact (he _ _ _ _ _ _ _ _ _ _ (congrArg _root_.DY.ProtocolEvent.ExecEntryT.ev h2)).elim)
    ht'

private theorem preserves_hsv_aliceStart (a b : Participant) (idStateIdx regIdxB : Nat)
    (bh : BundleHandles) :
    Preserves HandshakeSessionValid
      (_root_.DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh) := fun tr hInv =>
  step_aliceStart a b idStateIdx regIdxB bh hInv (hsv_quiet.rnd 32 hInv)
    fun ikA ikB _ spk _ pqpk _ opk _ _ _ _ _ _ _ _ _ _ _ _ => by
      set o := aliceOut tr ikA ikB spk pqpk opk
      set tr2 := (tr.append (RndE 32)).append (RndE 32)
      set tr5 := ((tr2.append (RndE 32)).append (NetE o.ek)).append (NetE o.ct)
      set tr7 := (tr5.append (⟨.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys⟩ :
        PQXDHEntry)).append (TREvE (.InitSession a b (dhPk (randTerm tr2.length 32)) o.spk))
      have ht7 : HandshakeSessionValid tr7 :=
        hsv_append_tr_nonRecvMK _ (by intros; exact nofun) (hsv_quiet.pqEv _ trivial
          (hsv_quiet.net _ (hsv_quiet.net _ (hsv_quiet.rnd 32 (hsv_quiet.rnd 32 (hsv_quiet.rnd 32 hInv))))))
      have had : ∀ a' b' ikA' ikB' spk' pqpk' opk' ek' ct' keys',
          tr7.getEventAt PQXDHEvent tr5.length =
            some (.AliceDone a' b' ikA' ikB' spk' pqpk' opk' ek' ct' keys') →
          ((aliceInitSt b o (randTerm tr2.length 32)).sessionInfo a).initiator = true ∧
            ((aliceInitSt b o (randTerm tr2.length 32)).sessionInfo a).me = a' := by
        intro _ _ _ _ _ _ _ _ _ _ hpev
        rw [bks_getEventAt_of_le PQXDHEvent (Trace.append_le _ _) (by simp)] at hpev
        have h1 := getEventAt_eq_some_iff.mp hpev
        rw [at?_append_here] at h1; injection h1 with h2; cases h2; exact ⟨rfl, rfl⟩
      exact hsv_append_storeTR a _ (fun _ => ⟨tr2.length, o.keys.rk, by simp [tr2], rfl⟩)
        (hsv_append_handshake (by simp)
          (fun _ => ⟨tr2.length, o.keys.rk, by simp [tr2], rfl⟩) had ht7)

private theorem preserves_hsv_bobStart (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    Preserves HandshakeSessionValid
      (_root_.DY.Libsignal.Composed.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) := fun _ hInv =>
  step_bobStart b a kh regIdxA mh pqIdx spqrMsgIdx hInv (hsv_quiet.rnd 32 hInv)
    (fun _ _ _ _ _ => hsv_quiet.net _ (hsv_quiet.rnd 32 hInv))
    (fun _ _ _ _ _ _ _ => hsv_quiet.pqEv _ trivial (hsv_quiet.net _ (hsv_quiet.rnd 32 hInv)))
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcons _ _ _ _ _ hInv4 _ =>
      step_decryptTail (P := HandshakeSessionValid) b _ _ _ _ _ _ _ _ _ hcons
        (hsv_bob_logHS (by intros; exact nofun)
          (Trace.le_trans _ _ _ (Trace.append_le _ _) (Trace.append_le _ _)) rfl
          (hsv_append_tr_nonRecvMK _ (by intros; exact nofun)
            (hsv_append_tr_nonRecvMK _ (by intros; exact nofun) (hsv_quiet.pqEv _ trivial hInv4))))
        (fun _ _ _ _ _ _ ht => hsv_append_tr_nonRecvMK _ (by intros; exact nofun) ht)
        (fun _ _ _ hs => hsv_append_mkRecv_storeTR b _ _ _ _ _ _ _ rfl rfl rfl (by rintro ⟨⟩)
          (hsv_append_tr_nonRecvMK _ (by intros; exact nofun) hs))

private theorem preserves_hsv_messageEncrypt (me : Participant) (stH coinsLen pqIdx : Nat) :
    Preserves HandshakeSessionValid
      (_root_.DY.Libsignal.TripleRatchet.messageEncrypt me stH coinsLen pqIdx) := fun tr hInv =>
  step_messageEncrypt me stH coinsLen pqIdx hInv
    (fun _ _ _ => hsv_quiet.net _ (hsv_quiet.rnd coinsLen (hsv_quiet.rnd 32 hInv)))
    fun st _ hst _ _ _ =>
      hsv_quiet.net _ (hsv_append_storeTR me _
        (fun hi => let ⟨t, rk, hlt, heq⟩ := hInv.stSid stH me st hst hi
          ⟨t, rk, Nat.lt_trans hlt (Nat.lt_of_lt_of_le (bks_lt_length_of_at? hst) (by simp; omega)), heq⟩)
        (hsv_append_tr_nonRecvMK _ (by intros; exact nofun)
          (hsv_append_tr_nonRecvMK _ (by intros; exact nofun)
            (hsv_quiet.net _ (hsv_quiet.rnd coinsLen (hsv_quiet.rnd 32 hInv))))))

private theorem preserves_hsv_messageDecrypt (me : Participant) (stH msgH pqIdx : Nat)
    (spqrMsgIdx : UInt32) :
    Preserves HandshakeSessionValid
      (_root_.DY.Libsignal.TripleRatchet.messageDecrypt me stH msgH pqIdx spqrMsgIdx) := fun tr hInv =>
  have hTail : ∀ {tr1} {st0 st : TRState} {msg : _root_.DY.Libsignal.TripleRatchet.TRSignalMsg}
      {c c' seed pqSalt m spqr'},
      (tr.at? stH : Option TRStEntry) = some ⟨⟨me, st0⟩⟩ →
      st.initiator = st0.initiator → st.sid = st0.sid → tr ≤ tr1 →
      _root_.DY.Libsignal.TripleRatchet.consumeMessageKey c msg.counter = some (seed, c') →
      HandshakeSessionValid tr1 →
      HandshakeSessionValid ((decryptTailAct me stH st msg c c' seed pqSalt m spqr').run tr1).2.val :=
    fun hst hinit hsid hle hcons h1 =>
      step_decryptTail (P := HandshakeSessionValid) me stH _ _ _ _ _ _ _ _ hcons h1
        (fun _ _ _ _ _ _ ht => hsv_append_tr_nonRecvMK _ (by intros; exact nofun) ht)
        (fun tSkip hleS _ hs =>
          hsv_append_mkRecv_storeTR me _ _ _ _ _ _ _ rfl rfl rfl
            (fun hi => let ⟨t, rk, hlt, heq⟩ := hInv.stSid stH me _ hst (hinit ▸ hi)
              ⟨t, rk, Nat.lt_of_lt_of_le (Nat.lt_trans hlt (bks_lt_length_of_at? hst))
                (Trace.length_le _ _ (Trace.le_trans _ _ _ hle
                  (Trace.le_trans _ _ _ hleS (Trace.append_le _ _)))), hsid.trans heq⟩)
            (hsv_append_tr_nonRecvMK _ (by intros; exact nofun) hs))
  step_messageDecrypt me stH msgH pqIdx spqrMsgIdx hInv (hsv_quiet.rnd 32 hInv)
    (fun _ _ _ _ _ ht _ => by
      rcases ht with rfl | rfl
      · exact hsv_quiet.net _ hInv
      · exact hsv_quiet.net _ (hsv_quiet.rnd 32 hInv))
    (fun _ _ _ _ _ _ _ _ _ _ hst _ _ _ _ hcons _ _ _ _ =>
      hTail hst rfl rfl (Trace.append_le _ _) hcons (hsv_quiet.net _ hInv))
    (fun _ _ _ _ _ _ _ _ _ hst0 _ _ _ _ _ hcons _ _ _ _ =>
      hTail hst0 rfl rfl
        (Trace.le_trans _ _ _ (Trace.append_le _ _) (Trace.le_trans _ _ _ (Trace.append_le _ _)
          (Trace.le_trans _ _ _ (Trace.append_le _ _) (Trace.append_le _ _))))
        hcons (hsv_append_tr_nonRecvMK _ (by intros; exact nofun)
          (hsv_append_tr_nonRecvMK _ (by intros; exact nofun)
            (hsv_quiet.net _ (hsv_quiet.rnd 32 hInv)))))

private theorem preserves_hsv_messageDecryptSkipped (me : Participant) (stH msgH evH pqIdx : Nat)
    (spqrMsgIdx : UInt32) :
    Preserves HandshakeSessionValid
      (_root_.DY.Libsignal.TripleRatchet.messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx) :=
  fun tr hInv => step_messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx hInv
    (fun _ _ _ _ _ => hsv_quiet.net _ hInv)
    fun st _ _ _ _ _ _ _ _ _ _ _ _ hst _ _ _ _ hs _ _ _ _ _ _ _ =>
      hsv_append_mkRecv_storeTR me _ _ _ _ _ _ _ (by rw [hs]; rfl) (by rw [hs]; rfl) (by rw [hs]; rfl)
        (fun hi => let ⟨t, rk, hlt, heq⟩ := hInv.stSid stH me st hst (by rw [hs] at hi; exact hi)
          ⟨t, rk, Nat.lt_trans hlt (Nat.lt_of_lt_of_le (bks_lt_length_of_at? hst) (by simp; omega)),
            by rw [hs]; exact heq⟩)
        (hsv_append_tr_nonRecvMK _ (by intros; exact nofun)
          (hsv_append_tr_nonRecvMK _ (by intros; exact nofun) (hsv_quiet.net _ hInv)))

/-- `HandshakeSessionValid` holds on every reachable composed trace. -/
theorem handshakeSessionValid_reachable {tr : ExecTrace} (hReach : tr.Reachable reachability) :
    HandshakeSessionValid tr :=
  hsv_quiet.reachable_induction handshakeSessionValid_nil
    preserves_hsv_aliceStart preserves_hsv_bobStart
    preserves_hsv_messageEncrypt preserves_hsv_messageDecrypt
    preserves_hsv_messageDecryptSkipped hReach

theorem stepsWF_reachable : ∀ (ss : List Step) {tr : ExecTrace},
    tr.Reachable reachability → StepsWF ss tr → (runSteps ss tr).Reachable reachability
  | [], _, hReach, _ => hReach
  | s :: ss, _, hReach, ⟨hpre, _, hwf⟩ =>
    stepsWF_reachable ss (Trace.Reachable.Step s.toInput hpre hReach) hwf

theorem stepsWF_le : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr
  | [], tr => Trace.le_refl tr
  | s :: ss, tr =>
    Trace.le_trans _ _ _ ((reachability.step s.toInput).2.run tr).2.property (stepsWF_le ss (s.next tr))

theorem modelRunWF_reachable {r : ProtocolSetup} {ss : List Step} (h : ModelRunWF r ss) :
    (runTrace r ss).Reachable reachability := stepsWF_reachable ss h.2.1 h.2.2.1

/-! ## `ppkOf` and `pendingPreKey` Monotonicity -/

/-- Session-descriptor form of `pendingPreKey`. -/
@[expose] def ppkOf (tr : ExecTrace) (s : SessionInfo) : Option (Bytes × Bytes) :=
  (List.range tr.length).findSome? fun i =>
    match tr.getEventAt ComposedEvent i with
    | some (.HandshakeSession s' d) =>
      if s' = s then
        match tr.getEventAt PQXDHEvent d with
        | some (.AliceDone _ _ _ _ _ _ _ ek ct _) => some (ek, ct)
        | _ => none
      else none
    | none => none

/-- No `ComposedEvent.HandshakeSession s _` with `s.me = alice` is logged at indices `≥ n₀`. -/
@[expose] def NoNewHsFrom (alice : Participant) (n₀ : Nat) (tr : ExecTrace) : Prop :=
  n₀ ≤ tr.length ∧
  ∀ m, n₀ ≤ m → m < tr.length → ∀ s d,
    tr.getEventAt ComposedEvent m = some (.HandshakeSession s d) → s.me ≠ alice

/-- No `TREvent.MessageKey s .receiver ..` with `s.me = alice` is logged at indices `≥ n₀`. -/
@[expose] def NoNewRecvMKFrom (alice : Participant) (n₀ : Nat) (tr : ExecTrace) : Prop :=
  n₀ ≤ tr.length ∧
  ∀ m, n₀ ≤ m → m < tr.length → ∀ s seed salt n rIdx par,
    tr.getEventAt TREvent m = some (.MessageKey s .receiver seed salt n rIdx par) →
    s.me ≠ alice

private theorem findSome?_filterMap {α β γ : Type _} (g : α → Option β) (f : β → Option γ) :
    ∀ l : List α, (l.filterMap g).findSome? f = l.findSome? fun x => (g x).bind f
  | [] => rfl
  | x :: xs => by
    cases gx : g x with
    | none => simp [List.filterMap_cons_none gx, gx, findSome?_filterMap g f xs]
    | some y =>
      simp only [List.filterMap_cons_some gx, List.findSome?_cons, gx, Option.bind_some]
      cases f y <;> simp [findSome?_filterMap g f xs]

theorem pendingPreKey_eq_ppkOf {tr : ExecTrace} {i : Nat} {p : Participant} {st : TRState}
    (h : (tr.at? i : Option TRStEntry) = some ⟨⟨p, st⟩⟩) :
    pendingPreKey tr i =
      if sessionHasDecrypted tr (st.sessionInfo p) i then none else ppkOf tr (st.sessionInfo p) := by
  unfold pendingPreKey DY.ExecTrace.getLocalStateAt
    DY.Libsignal.Composed.Refinement.sessionHandshakeEvents ppkOf
  rw [h, Option.map_some]; dsimp only
  split_ifs with hdec
  · rfl
  · rw [findSome?_filterMap]
    refine congrArg (fun fn => (List.range tr.length).findSome? fn) (funext fun j => ?_)
    rcases tr.getEventAt ComposedEvent j with _ | ⟨s', d⟩
    · rfl
    · by_cases hs : s' = st.sessionInfo p
      · simp only [hs, ↓reduceIte]
        rcases tr.getEventAt PQXDHEvent d with _ | pqev <;> [rfl; cases pqev <;> rfl]
      · simp [hs]

theorem ppkOf_eq_none_of_initiator_false {tr : ExecTrace} (hv : HandshakeSessionValid tr)
    {s : SessionInfo} (hinit : s.initiator = false) : ppkOf tr s = none := by
  unfold ppkOf; rw [List.findSome?_eq_none_iff]; intro i _
  rcases hev : tr.getEventAt ComposedEvent i with _ | ⟨s', d⟩
  · rfl
  · dsimp only
    by_cases hs : s' = s
    · subst hs; simp only [↓reduceIte]
      rcases hpq : tr.getEventAt PQXDHEvent d with _ | ev_pq
      · rfl
      · cases ev_pq with
        | AliceDone a b ikA ikB spk pqpk opk ek ct keys =>
          have htrue := ((hv.hs i s' d hev).2.2 a b ikA ikB spk pqpk opk ek ct keys hpq).1
          rw [hinit] at htrue; cases htrue
        | _ => rfl
    · simp [hs]

theorem pendingPreKey_eq_none_of_initiator_false {tr : ExecTrace} (hv : HandshakeSessionValid tr)
    {i : Nat} {p : Participant} {st : TRState}
    (hat : (tr.at? i : Option TRStEntry) = some ⟨⟨p, st⟩⟩)
    (hinit : st.initiator = false) : pendingPreKey tr i = none := by
  rw [pendingPreKey_eq_ppkOf hat,
    ppkOf_eq_none_of_initiator_false hv (show (st.sessionInfo p).initiator = false from hinit),
    ite_self]

private theorem findSome?_congr_mem {α β : Type} {xs : List α} {f g : α → Option β}
    (hfg : ∀ x ∈ xs, f x = g x) : xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?_cons, hfg x List.mem_cons_self]
    cases g x with
    | none => exact ih fun y hy => hfg y (List.mem_cons_of_mem x hy)
    | some _ => rfl

private theorem any_congr_mem {α : Type} {xs : List α} {f g : α → Bool}
    (hfg : ∀ x ∈ xs, f x = g x) : xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, hfg x List.mem_cons_self,
      ih fun y hy => hfg y (List.mem_cons_of_mem x hy)]

theorem sessionHasDecrypted_of_le {tr tr' : ExecTrace} (hle : tr ≤ tr')
    {s : SessionInfo} {i : Nat} (hi : i ≤ tr.length) :
    sessionHasDecrypted tr' s i = sessionHasDecrypted tr s i := by
  unfold sessionHasDecrypted
  exact any_congr_mem fun j hj => by
    rw [bks_getEventAt_of_le TREvent hle (Nat.lt_of_lt_of_le (List.mem_range.mp hj) hi)]

theorem sessionHasDecrypted_mono_true {tr tr' : ExecTrace} (hle : tr ≤ tr')
    {s : SessionInfo} {i j : Nat} (hi : i ≤ tr.length) (hij : i ≤ j)
    (hdec : sessionHasDecrypted tr s i = true) :
    sessionHasDecrypted tr' s j = true := by
  unfold sessionHasDecrypted at hdec ⊢; rw [List.any_eq_true] at hdec ⊢
  obtain ⟨m, hm_range, hm⟩ := hdec
  have hm_lt_i := List.mem_range.mp hm_range
  exact ⟨m, List.mem_range.mpr (Nat.lt_of_lt_of_le hm_lt_i hij),
    by rwa [bks_getEventAt_of_le TREvent hle (Nat.lt_of_lt_of_le hm_lt_i hi)]⟩

theorem sessionHasDecrypted_eq_false_of_current_and_noRecv {tr tr' : ExecTrace}
    (hv : HandshakeSessionValid tr) (hle : tr ≤ tr')
    {p : Participant} {k₀ k : Nat} {st₀ : TRState}
    (hat₀ : (tr.at? k₀ : Option TRStEntry) = some ⟨⟨p, st₀⟩⟩)
    (hcur₀ : isCurrentSnapshot tr k₀ = true)
    (hdec₀ : sessionHasDecrypted tr (st₀.sessionInfo p) k₀ = false)
    (hk : k ≤ tr'.length) (hnoRecv : NoNewRecvMKFrom p tr.length tr') :
    sessionHasDecrypted tr' (st₀.sessionInfo p) k = false := by
  unfold sessionHasDecrypted; rw [List.any_eq_false]; intro m hm_range
  have hm_lt_k := List.mem_range.mp hm_range
  by_cases hm_tr : m < tr.length
  · rw [bks_getEventAt_of_le TREvent hle hm_tr]
    by_cases hm_k₀ : m < k₀
    · unfold sessionHasDecrypted at hdec₀; rw [List.any_eq_false] at hdec₀
      exact hdec₀ m (List.mem_range.mpr hm_k₀)
    · rcases hev : tr.getEventAt TREvent m with _ | ev_tr
      · simp
      · cases ev_tr with
        | MessageKey s' dir seed salt n rIdx par =>
          cases dir <;> try simp
          intro hs_eq; subst hs_eq
          obtain ⟨_, st_m, hat_m, hinit_m⟩ := hv.mkRecv m _ seed salt n rIdx par hev
          rw [isCurrentSnapshot_false_of_later hat₀ hat_m (by omega) hinit_m] at hcur₀; cases hcur₀
        | _ => simp
  · rcases hev : tr'.getEventAt TREvent m with _ | ev_tr
    · simp
    · cases ev_tr with
      | MessageKey s' dir seed salt n rIdx par =>
        cases dir <;> try simp
        intro hs_eq
        exact hnoRecv.2 m (Nat.le_of_not_lt hm_tr) (Nat.lt_of_lt_of_le hm_lt_k hk)
          s' seed salt n rIdx par hev (congrArg SessionInfo.me hs_eq)
      | _ => simp

private theorem ppkOf_split_le {tr tr' : ExecTrace} (hv : HandshakeSessionValid tr) (hle : tr ≤ tr')
    (s : SessionInfo) :
    ppkOf tr' s = (ppkOf tr s).or
      ((List.range' tr.length (tr'.length - tr.length)).findSome? fun i =>
        match tr'.getEventAt ComposedEvent i with
        | some (.HandshakeSession s' d) =>
          if s' = s then
            match tr'.getEventAt PQXDHEvent d with
            | some (.AliceDone _ _ _ _ _ _ _ ek ct _) => some (ek, ct)
            | _ => none
          else none
        | none => none) := by
  have hlen := Trace.length_le tr tr' hle
  have hrange : List.range tr'.length =
      List.range tr.length ++ List.range' tr.length (tr'.length - tr.length) := by
    conv => lhs; rw [show tr'.length = tr.length + (tr'.length - tr.length) by omega]
    rw [List.range_eq_range', List.range_eq_range', ← List.range'_append_1]; simp
  conv => lhs; unfold ppkOf
  rw [hrange, List.findSome?_append]; congr 1; unfold ppkOf
  refine findSome?_congr_mem fun i hi => ?_
  have hilt := List.mem_range.mp hi
  rw [bks_getEventAt_of_le ComposedEvent hle hilt]
  rcases hev : tr.getEventAt ComposedEvent i with _ | ⟨s', d⟩
  · rfl
  · dsimp only
    rw [bks_getEventAt_of_le PQXDHEvent hle (Nat.lt_trans (hv.hs i s' d hev).1 hilt)]

theorem ppkOf_mono {tr tr' : ExecTrace} (hv : HandshakeSessionValid tr) (hle : tr ≤ tr')
    {s : SessionInfo} {val : Bytes × Bytes} (h : ppkOf tr s = some val) :
    ppkOf tr' s = some val := by rw [ppkOf_split_le hv hle s, h]; rfl

theorem ppkOf_eq_of_noHs {tr tr' : ExecTrace} (hv : HandshakeSessionValid tr) (hle : tr ≤ tr')
    {p : Participant} (hnoHs : NoNewHsFrom p tr.length tr')
    {s : SessionInfo} (hs_me : s.me = p) : ppkOf tr' s = ppkOf tr s := by
  rw [ppkOf_split_le hv hle s]
  refine Eq.trans (congrArg (Option.or (ppkOf tr s)) ?_) Option.or_none
  rw [List.findSome?_eq_none_iff]; intro m hm; rw [List.mem_range'_1] at hm
  have hlen := Trace.length_le tr tr' hle
  rcases hev : tr'.getEventAt ComposedEvent m with _ | ⟨s', d⟩
  · rfl
  · dsimp only; by_cases hs : s' = s
    · exact False.elim (hnoHs.2 m hm.1 (by omega) s' d hev ((congrArg SessionInfo.me hs).trans hs_me))
    · simp [hs]

theorem pendingPreKey_mono {tr tr' : ExecTrace} (hv : HandshakeSessionValid tr) (hle : tr ≤ tr')
    {i : Nat} {val : Bytes × Bytes} (h : pendingPreKey tr i = some val) :
    pendingPreKey tr' i = some val := by
  rcases hat : (tr.at? i : Option TRStEntry) with _ | ⟨⟨p, st⟩⟩
  · unfold pendingPreKey DY.ExecTrace.getLocalStateAt at h; rw [hat] at h; cases h
  · rw [pendingPreKey_eq_ppkOf hat] at h
    rw [pendingPreKey_eq_ppkOf (at?_le_some hle hat),
      sessionHasDecrypted_of_le hle (Nat.le_of_lt (bks_lt_length_of_at? hat))]
    cases hdec : sessionHasDecrypted tr (st.sessionInfo p) i
    · rw [hdec] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ppkOf_mono hv hle h
    · rw [hdec] at h; cases h

theorem pendingPreKey_eq_of_sinfo {tr tr' : ExecTrace} (hv : HandshakeSessionValid tr)
    (hle : tr ≤ tr') {i j : Nat} {p : Participant} {st st' : TRState}
    {val : Bytes × Bytes}
    (hi : (tr.at? i : Option TRStEntry) = some ⟨⟨p, st⟩⟩)
    (hcur : isCurrentSnapshot tr i = true)
    (hj : (tr'.at? j : Option TRStEntry) = some ⟨⟨p, st'⟩⟩)
    (hs : st.sessionInfo p = st'.sessionInfo p)
    (hnoRecv : NoNewRecvMKFrom p tr.length tr') (h : pendingPreKey tr i = some val) :
    pendingPreKey tr' j = some val := by
  rw [pendingPreKey_eq_ppkOf hi] at h
  cases hdec : sessionHasDecrypted tr (st.sessionInfo p) i
  · rw [hdec] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hdec' := sessionHasDecrypted_eq_false_of_current_and_noRecv hv hle hi hcur hdec
      (Nat.le_of_lt (bks_lt_length_of_at? hj)) hnoRecv
    rw [pendingPreKey_eq_ppkOf hj, ← hs, hdec']; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ppkOf_mono hv hle h
  · rw [hdec] at h; cases h

/-! ## `AlicePendingKeysOn` and `AliceRecordPendingInSession` Transport -/

theorem alicePendingKeysOn_ext {interp' : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {alice : Participant} {tr tr' : ExecTrace} {bk kct : HwBytes}
    (hv : HandshakeSessionValid tr) (hle : tr ≤ tr') (hnew : NewBobSinfo alice tr tr')
    (hnoRecv : NoNewRecvMKFrom alice tr.length tr')
    (h : AlicePendingKeysOn interp' S g alice tr bk kct) :
    AlicePendingKeysOn interp' S g alice tr' bk kct := by
  intro k st hst hcur
  have hat := bks_stored_of_getLocalState hst
  by_cases hk : k < tr.length
  · have hat₀ : (tr.at? k : Option TRStEntry) = some ⟨⟨alice, st⟩⟩ := by
      rwa [at?_of_le_lt hle hk] at hat
    obtain ⟨ek, ct, hppk, hbk, hkct⟩ := h k st (bks_getLocalState_of_stored hat₀)
      (isCurrentSnapshot_of_le_of_lt hle hk hcur)
    exact ⟨ek, ct, pendingPreKey_mono hv hle hppk, hbk, hkct⟩
  · obtain ⟨k₀, st₀, hat₀, hcur₀, hs⟩ := hnew k st (Nat.le_of_not_lt hk) hat
    obtain ⟨ek, ct, hppk, hbk, hkct⟩ := h k₀ st₀ (bks_getLocalState_of_stored hat₀) hcur₀
    exact ⟨ek, ct, pendingPreKey_eq_of_sinfo hv hle hat₀ hcur₀ hat hs hnoRecv hppk, hbk, hkct⟩

theorem aliceNotPendingOn_ext {alice : Participant} {tr tr' : ExecTrace}
    (hv : HandshakeSessionValid tr) (hle : tr ≤ tr') (hnew : NewBobSinfo alice tr tr')
    (hnoHs : NoNewHsFrom alice tr.length tr') (h : AliceNotPendingOn alice tr) :
    AliceNotPendingOn alice tr' := by
  intro k st hst hcur
  have hat := bks_stored_of_getLocalState hst
  by_cases hk : k < tr.length
  · have hat₀ : (tr.at? k : Option TRStEntry) = some ⟨⟨alice, st⟩⟩ := by
      rwa [at?_of_le_lt hle hk] at hat
    have hnone₀ := h k st (bks_getLocalState_of_stored hat₀)
      (isCurrentSnapshot_of_le_of_lt hle hk hcur)
    rw [pendingPreKey_eq_ppkOf hat₀] at hnone₀
    rw [pendingPreKey_eq_ppkOf hat, sessionHasDecrypted_of_le hle (Nat.le_of_lt hk),
      ppkOf_eq_of_noHs hv hle hnoHs rfl]
    exact hnone₀
  · obtain ⟨k₀, st₀, hat₀, hcur₀, hs⟩ := hnew k st (Nat.le_of_not_lt hk) hat
    have hnone₀ := h k₀ st₀ (bks_getLocalState_of_stored hat₀) hcur₀
    have hk₀_lt := bks_lt_length_of_at? hat₀
    rw [pendingPreKey_eq_ppkOf hat₀] at hnone₀; rw [pendingPreKey_eq_ppkOf hat, ← hs]
    cases hdec₀ : sessionHasDecrypted tr (st₀.sessionInfo alice) k₀
    · rw [hdec₀] at hnone₀; simp only [Bool.false_eq_true, ↓reduceIte] at hnone₀
      rw [ppkOf_eq_of_noHs hv hle hnoHs rfl, hnone₀, ite_self]
    · rw [sessionHasDecrypted_mono_true hle (Nat.le_of_lt hk₀_lt)
        (Nat.le_trans (Nat.le_of_lt hk₀_lt) (Nat.le_of_not_lt hk)) hdec₀]; rfl

/-! ## Step-Level Preservation -/

private theorem step_next_of_quiet {P : ExecTrace → Prop} {tr : ExecTrace} {s : Step}
    (hq : QuietAppendPres P) (hInv : P tr)
    (hA : ∀ a b i r bh, s = .aliceStart a b i r bh → P (s.next tr))
    (hB : ∀ b a k r m p q, s = .bobStart b a k r m p q → P (s.next tr))
    (hE : ∀ me st c p, s = .messageEncrypt me st c p → P (s.next tr))
    (hD : ∀ me st m p q, s = .messageDecrypt me st m p q → P (s.next tr))
    (hDS : ∀ me st m e p q, s = .messageDecryptSkipped me st m e p q → P (s.next tr)) :
    P (s.next tr) := by
  cases s with
  | network m => exact hq.sendMessage m tr hInv
  | registerIdentity p => exact hq.registerIdentity p tr hInv
  | registerCorruptIdentity p i => exact hq.registerCorruptIdentity p i tr hInv
  | genSignedPrekey b i => exact hq.genSignedPrekey b i tr hInv
  | genPQPrekey b i => exact hq.genPQPrekey b i tr hInv
  | genOneTimePrekey b => exact hq.genOneTimePrekey b tr hInv
  | aliceStart _ _ _ _ _ => exact hA _ _ _ _ _ rfl
  | bobStart _ _ _ _ _ _ _ => exact hB _ _ _ _ _ _ _ rfl
  | messageEncrypt _ _ _ _ => exact hE _ _ _ _ rfl
  | messageEncryptAbort me st => exact hq.messageEncryptAbort me st tr hInv
  | messageDecrypt _ _ _ _ _ => exact hD _ _ _ _ _ rfl
  | messageDecryptSkipped _ _ _ _ _ _ => exact hDS _ _ _ _ _ _ rfl
  | exposeKey me st k => exact hq.exposeKey me st k tr hInv
  | exposeSpqr me st => exact hq.exposeSpqr me st tr hInv
  | exposeSkipped e => exact hq.exposeSkipped e tr hInv
  | compromiseIK p i => exact hq.compromiseIK p i tr hInv
  | compromiseSPK b i => exact hq.compromiseSPK b i tr hInv
  | compromisePQSPK b i => exact hq.compromisePQSPK b i tr hInv
  | compromiseOPK b i => exact hq.compromiseOPK b i tr hInv
  | breakDH => exact hq.breakDH tr hInv
  | breakKEM => exact hq.breakKEM tr hInv
  | invertDH p => exact hq.invertDH p tr hInv
  | invertKEM p => exact hq.invertKEM p tr hInv

private theorem step_next_of_session {P : ExecTrace → Prop}
    {allowHs allowRecv : Participant → Prop} {tr : ExecTrace} {s : Step}
    (hs : SessionAppendPres P allowHs allowRecv (fun _ => True)) (hInv : P tr)
    (hHsA : ∀ a b i r bh, s = .aliceStart a b i r bh → allowHs a)
    (hHsB : ∀ b a k r m p q, s = .bobStart b a k r m p q → allowHs b ∧ allowRecv b)
    (hD : ∀ me st m p q, s = .messageDecrypt me st m p q → allowRecv me)
    (hDS : ∀ me st m e p q, s = .messageDecryptSkipped me st m e p q → allowRecv me) :
    P (s.next tr) :=
  step_next_of_quiet hs.toQuietAppendPres hInv
    (fun a b i r bh heq => heq ▸ hs.aliceStart a b i r bh (hHsA _ _ _ _ _ heq) trivial tr hInv)
    (fun b a k r m p q heq =>
      let ⟨h1, h2⟩ := hHsB _ _ _ _ _ _ _ heq
      heq ▸ hs.bobStart b a k r m p q h1 h2 trivial tr hInv)
    (fun me st c p heq => heq ▸ hs.messageEncrypt me st c p trivial tr hInv)
    (fun me st m p q heq => heq ▸ hs.messageDecrypt me st m p q (hD _ _ _ _ _ heq) trivial tr hInv)
    (fun me st m e p q heq =>
      heq ▸ hs.messageDecryptSkipped me st m e p q (hDS _ _ _ _ _ _ heq) trivial tr hInv)

/-- `s` is neither `aliceStart alice ..` nor `bobStart alice ..`. -/
@[expose] def StepNoStartFor (alice : Participant) (s : Step) : Prop :=
  (∀ b idIdx regB bh, s ≠ .aliceStart alice b idIdx regB bh) ∧
  (∀ a kh regA mh pqIdx spqrIdx, s ≠ .bobStart alice a kh regA mh pqIdx spqrIdx)

/-- `s` is neither an `alice` session start nor an `alice` message decrypt. -/
@[expose] def StepNoAliceInitOrRecv (alice : Participant) (s : Step) : Prop :=
  StepNoStartFor alice s ∧
  (∀ stateIdx msgIdx pqIdx spqrIdx, s ≠ .messageDecrypt alice stateIdx msgIdx pqIdx spqrIdx) ∧
  (∀ stateIdx msgIdx k pqIdx spqrIdx,
    s ≠ .messageDecryptSkipped alice stateIdx msgIdx k pqIdx spqrIdx)

private theorem stepNoAliceInitOrRecv_of_invisible {alice : Participant} {s : Step}
    (h : s.cls = .invisible) : StepNoAliceInitOrRecv alice s :=
  ⟨⟨(by rintro _ _ _ _ rfl; cases h), (by rintro _ _ _ _ _ _ rfl; cases h)⟩,
   (by rintro _ _ _ _ rfl; cases h), (by rintro _ _ _ _ _ rfl; cases h)⟩

private theorem stepNoAliceInitOrRecv_of_leak {alice : Participant} {s : Step} (h : s.IsLeak) :
    StepNoAliceInitOrRecv alice s :=
  ⟨⟨(by rintro _ _ _ _ rfl; cases h), (by rintro _ _ _ _ _ _ rfl; cases h)⟩,
   (by rintro _ _ _ _ rfl; cases h), (by rintro _ _ _ _ _ rfl; cases h)⟩

private theorem bkNew_session_pres (alice : Participant) (tr : ExecTrace) :
    SessionAppendPres (BkNew alice tr) (fun _ => True) (fun _ => True) (fun p => p ≠ alice) :=
  SessionAppendPres.mk'
    (fun m h => bkNew_append_non_st (NetE m) rfl h)
    (fun n h => bkNew_append_non_st (RndE n) rfl h)
    (fun ev h => bkNew_append_non_st (⟨ev⟩ : PQXDHEntry) rfl h)
    (fun p st h => bkNew_append_non_st
      (⟨⟨p, st⟩⟩ : _root_.DY.PersistentGlobalState.State.ExecEntryT
        (_root_.DY.PersistentLocalState.LocalState PQXDHState)) rfl h)
    (fun ev _ h => bkNew_append_non_st (TREvE ev) rfl h)
    (fun _ _ _ _ _ _ _ h => bkNew_append_non_st (TREvE _) rfl h)
    (fun _ _ hp h => bkNew_append_st_ne hp h)
    (fun s d _ h => bkNew_append_non_st (CEvE (.HandshakeSession s d)) rfl h)

theorem bkNew_step {alice : Participant} {tr : ExecTrace} {s : Step}
    (hnoA : ∀ b idIdx regB bh, s ≠ .aliceStart alice b idIdx regB bh)
    (hnoB : ∀ a kh regA mh pqIdx spqrIdx, s ≠ .bobStart alice a kh regA mh pqIdx spqrIdx) :
    BkNew alice tr (s.next tr) :=
  step_next_of_quiet (bkNew_session_pres alice tr).toQuietAppendPres (bkNew_refl alice tr)
    (fun a b idIdx regB bh heq => by
      subst heq
      exact (bkNew_session_pres alice tr).aliceStart a b idIdx regB bh trivial
        (fun ha => hnoA b idIdx regB bh (by subst ha; rfl)) tr (bkNew_refl alice tr))
    (fun b a kh regA mh pqIdx spqrIdx heq => by
      subst heq
      exact (bkNew_session_pres alice tr).bobStart b a kh regA mh pqIdx spqrIdx trivial trivial
        (fun hb => hnoB a kh regA mh pqIdx spqrIdx (by subst hb; rfl)) tr (bkNew_refl alice tr))
    (fun me stH cLen pqIdx heq => by subst heq; exact bkNew_messageEncrypt me stH cLen pqIdx)
    (fun me stH msgH pqIdx spqrIdx heq => by
      subst heq; exact bkNew_messageDecrypt me stH msgH pqIdx spqrIdx)
    (fun me stH msgH evH pqIdx spqrIdx heq => by
      subst heq; exact bkNew_messageDecryptSkipped me stH msgH evH pqIdx spqrIdx)

private theorem noNewEv_append {Ev E : Type}
    [ExecTraceTypes.Has (_root_.DY.ProtocolEvent.ExecEntryT Ev)] [ExecTraceTypes.Has E]
    {Q : Ev → Prop} {n₀ : Nat} {tr : ExecTrace} (e : E)
    (he : ∀ ev : Ev,
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (_root_.DY.ProtocolEvent.ExecEntryT Ev)) = some ⟨ev⟩ → Q ev)
    (h : n₀ ≤ tr.length ∧ ∀ m, n₀ ≤ m → m < tr.length → ∀ ev, tr.getEventAt Ev m = some ev → Q ev) :
    n₀ ≤ (tr.append e).length ∧
      ∀ m, n₀ ≤ m → m < (tr.append e).length → ∀ ev, (tr.append e).getEventAt Ev m = some ev → Q ev :=
  ⟨Nat.le_trans h.1 (by simp), fun m hm _ ev hev =>
    (getEventAt_append_cases hev).elim (fun ⟨hlt, h₀⟩ => h.2 m hm hlt ev h₀) (fun ⟨_, hp⟩ => he ev hp)⟩

private theorem noNewHs_append {E : Type} [ExecTraceTypes.Has E] {alice : Participant}
    {n₀ : Nat} {tr : ExecTrace} (e : E)
    (he : ∀ s d,
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option CEntry) =
        some ⟨.HandshakeSession s d⟩ → s.me ≠ alice)
    (h : NoNewHsFrom alice n₀ tr) : NoNewHsFrom alice n₀ (tr.append e) := by
  have h' := noNewEv_append (Ev := ComposedEvent) (Q := fun | .HandshakeSession s _ => s.me ≠ alice)
    e (fun ev hp => match ev, hp with | .HandshakeSession s d, hp => he s d hp)
    ⟨h.1, fun m hm hlt ev hev => match ev, hev with | .HandshakeSession s d, hev => h.2 m hm hlt s d hev⟩
  exact ⟨h'.1, fun m hm hlt s d hev => h'.2 m hm hlt (.HandshakeSession s d) hev⟩

private theorem noNewHs_other {E : Type} [ExecTraceTypes.Has E] {alice : Participant}
    {n₀ : Nat} {tr : ExecTrace} (e : E) (h : NoNewHsFrom alice n₀ tr)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option CEntry) = none := by rfl) :
    NoNewHsFrom alice n₀ (tr.append e) :=
  noNewHs_append e (by simp [hnone]) h

private theorem noNewHs_session_pres (alice : Participant) (n₀ : Nat) :
    SessionAppendPres (NoNewHsFrom alice n₀) (fun p => p ≠ alice) (fun _ => True) (fun _ => True) :=
  SessionAppendPres.mk' (fun m h => noNewHs_other (NetE m) h) (fun n h => noNewHs_other (RndE n) h)
    (fun ev h => noNewHs_other (⟨ev⟩ : PQXDHEntry) h)
    (fun p st h => noNewHs_other
      (⟨⟨p, st⟩⟩ : _root_.DY.PersistentGlobalState.State.ExecEntryT (LocalState PQXDHState)) h)
    (fun ev _ h => noNewHs_other (TREvE ev) h) (fun _ _ _ _ _ _ _ h => noNewHs_other (TREvE _) h)
    (fun p st _ h => noNewHs_other (⟨⟨p, st⟩⟩ : TRStEntry) h)
    (fun _ _ hne => noNewHs_append (CEvE (.HandshakeSession _ _)) fun _ _ hc => by
      change some (CEvE (.HandshakeSession _ _)) = _ at hc
      injection hc with h1; injection h1 with h2; cases h2; exact hne)

theorem noNewHs_step {alice : Participant} {n₀ : Nat} {tr : ExecTrace} {s : Step}
    (hno : StepNoStartFor alice s) (hInv : NoNewHsFrom alice n₀ tr) :
    NoNewHsFrom alice n₀ (s.next tr) :=
  step_next_of_session (noNewHs_session_pres alice n₀) hInv
    (fun _ b i r bh heq ha => hno.1 b i r bh (ha ▸ heq))
    (fun _ a k r m p q heq => ⟨fun hb => hno.2 a k r m p q (hb ▸ heq), trivial⟩)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)

private theorem noNewRecvMK_append {E : Type} [ExecTraceTypes.Has E] {alice : Participant}
    {n₀ : Nat} {tr : ExecTrace} (e : E)
    (he : ∀ s seed salt n rIdx par,
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (_root_.DY.ProtocolEvent.ExecEntryT TREvent)) =
        some ⟨.MessageKey s .receiver seed salt n rIdx par⟩ → s.me ≠ alice)
    (h : NoNewRecvMKFrom alice n₀ tr) : NoNewRecvMKFrom alice n₀ (tr.append e) := by
  have h' := noNewEv_append (Ev := TREvent)
    (Q := fun ev => ∀ s seed salt n rIdx par,
      ev = .MessageKey s .receiver seed salt n rIdx par → s.me ≠ alice)
    e (fun ev hp s seed salt n rIdx par heq => he s seed salt n rIdx par (heq ▸ hp))
    ⟨h.1, fun m hm hlt ev hev s seed salt n rIdx par heq => h.2 m hm hlt s seed salt n rIdx par (heq ▸ hev)⟩
  exact ⟨h'.1, fun m hm hlt s seed salt n rIdx par hev => h'.2 m hm hlt _ hev _ _ _ _ _ _ rfl⟩

private theorem noNewRecvMK_other {E : Type} [ExecTraceTypes.Has E] {alice : Participant}
    {n₀ : Nat} {tr : ExecTrace} (e : E) (h : NoNewRecvMKFrom alice n₀ tr)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (_root_.DY.ProtocolEvent.ExecEntryT TREvent)) = none := by rfl) :
    NoNewRecvMKFrom alice n₀ (tr.append e) :=
  noNewRecvMK_append e (by simp [hnone]) h

private theorem noNewRecvMK_session_pres (alice : Participant) (n₀ : Nat) :
    SessionAppendPres (NoNewRecvMKFrom alice n₀)
      (fun _ => True) (fun p => p ≠ alice) (fun _ => True) :=
  SessionAppendPres.mk' (fun m h => noNewRecvMK_other (NetE m) h) (fun n h => noNewRecvMK_other (RndE n) h)
    (fun ev h => noNewRecvMK_other (⟨ev⟩ : PQXDHEntry) h)
    (fun p st h => noNewRecvMK_other
      (⟨⟨p, st⟩⟩ : _root_.DY.PersistentGlobalState.State.ExecEntryT (LocalState PQXDHState)) h)
    (fun ev hnot => noNewRecvMK_append (TREvE ev) fun s seed salt n rIdx par hc => by
      change some (TREvE ev) = _ at hc; injection hc with h1; injection h1 with h2
      exact (hnot s seed salt n rIdx par h2).elim)
    (fun _ _ _ _ _ _ hne => noNewRecvMK_append (TREvE _) fun _ _ _ _ _ _ hc => by
      change some (TREvE _) = _ at hc; injection hc with h1; injection h1 with h2
      injection h2 with hs; subst hs; exact hne)
    (fun p st _ h => noNewRecvMK_other (⟨⟨p, st⟩⟩ : TRStEntry) h)
    (fun s d _ h => noNewRecvMK_other (CEvE (.HandshakeSession s d)) h)

theorem noNewRecvMK_step {alice : Participant} {n₀ : Nat} {tr : ExecTrace} {s : Step}
    (hno : StepNoAliceInitOrRecv alice s) (hInv : NoNewRecvMKFrom alice n₀ tr) :
    NoNewRecvMKFrom alice n₀ (s.next tr) :=
  step_next_of_session (noNewRecvMK_session_pres alice n₀) hInv
    (fun _ _ _ _ _ _ => trivial)
    (fun _ a k r m p q heq => ⟨trivial, fun hb => hno.1.2 a k r m p q (hb ▸ heq)⟩)
    (fun _ st m p q heq hme => hno.2.1 st m p q (hme ▸ heq))
    (fun _ st m e p q heq hme => hno.2.2 st m e p q (hme ▸ heq))

private theorem runSteps_pres {P : ExecTrace → Prop} {Q : Step → Prop}
    (hstep : ∀ {tr s}, Q s → P tr → P (s.next tr)) :
    ∀ (ss : List Step) {tr : ExecTrace}, P tr → (∀ s ∈ ss, Q s) → P (runSteps ss tr)
  | [], _, h, _ => h
  | s :: ss, _, h, hq => runSteps_pres hstep ss (hstep (hq s List.mem_cons_self) h)
      (fun s' hs' => hq s' (List.mem_cons_of_mem s hs'))

theorem noNewHs_runSteps {alice : Participant} {n₀ : Nat} (ss : List Step) {tr : ExecTrace}
    (h : NoNewHsFrom alice n₀ tr) (hno : ∀ s ∈ ss, StepNoStartFor alice s) :
    NoNewHsFrom alice n₀ (runSteps ss tr) := runSteps_pres noNewHs_step ss h hno

theorem noNewRecvMK_runSteps {alice : Participant} {n₀ : Nat} (ss : List Step) {tr : ExecTrace}
    (h : NoNewRecvMKFrom alice n₀ tr) (hno : ∀ s ∈ ss, StepNoAliceInitOrRecv alice s) :
    NoNewRecvMKFrom alice n₀ (runSteps ss tr) := runSteps_pres noNewRecvMK_step ss h hno

theorem newBobSinfo_step_ua {alice : Participant} {tr : ExecTrace} {s : Step}
    (hReach : tr.Reachable reachability) (hpre : s.PreCond tr) (hno : StepNoStartFor alice s) :
    NewBobSinfo alice tr (s.next tr) :=
  newBobSinfo_of_bkNew ((reachability.step s.toInput).2.run tr).2.property
    (Symbolic.Swarm.CREF.TR.messageKeyCurrentInv_reachable (Trace.Reachable.Step s.toInput hpre hReach))
    (bkNew_step hno.1 hno.2)

theorem newBobSinfo_runSteps_ua {alice : Participant} :
    ∀ (ss : List Step) {tr : ExecTrace},
      tr.Reachable reachability → StepsWF ss tr →
      (∀ s ∈ ss, StepNoStartFor alice s) → NewBobSinfo alice tr (runSteps ss tr)
  | [], tr, _, _, _ => newBobSinfo_refl alice tr
  | s :: ss, tr, hReach, ⟨hpre, _, hwf⟩, hno =>
    newBobSinfo_trans ((reachability.step s.toInput).2.run tr).2.property
      (stepsWF_le ss (s.next tr))
      (newBobSinfo_step_ua hReach hpre (hno s List.mem_cons_self))
      (newBobSinfo_runSteps_ua ss (Trace.Reachable.Step s.toInput hpre hReach) hwf
        (fun s' hs' => hno s' (List.mem_cons_of_mem s hs')))

/-! ## `MatchesEventsM` Step Filtering and Splitting -/

theorem matchesEventsAtM_forall_steps {m : UAMode} {interp' : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {P : Step → Prop} {Q : RunEvent → Prop}
    (hInv : ∀ s, s.cls = .invisible → P s)
    (hRun : ∀ initIds tr s ev v, RunMatches interp' r S g tr s ev v initIds → Q ev → P s)
    (hEnv : ∀ tr s ev v, EnvMatchesM m interp' r S g tr s ev v → P s)
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {evs : List CliEvent} {vis : List VisEntry}
    (hm : MatchesEventsAtM m interp' r S g initIds tr ss evs vis)
    (hevs : ∀ ev, .run ev ∈ evs → Q ev) : ∀ s ∈ ss, P s :=
  matchesEventsAtM_rec
    (P := fun _ _ ss evs _ => (∀ ev, .run ev ∈ evs → Q ev) → ∀ s ∈ ss, P s)
    (fun _ _ _ hinv _ s hs => hInv s (hinv s hs))
    (fun initIds₀ _ _ _ _ ev _ v _ hpre hrm _ ih hevs' s hs =>
      (List.mem_append.mp hs).elim (fun hsp => hInv s (hpre s hsp))
        (fun hsr => (List.mem_cons.mp hsr).elim
          (fun heq => heq ▸ hRun initIds₀ _ _ ev v hrm (hevs' ev List.mem_cons_self))
          (ih (fun ev' hev' => hevs' ev' (List.mem_cons_of_mem _ hev')) s)))
    (fun _ _ _ _ _ _ _ hpre _ _ ih hevs' s hs =>
      (List.mem_append.mp hs).elim (fun hsp => hInv s (hpre s hsp))
        (ih (fun ev hev => hevs' ev (List.mem_cons_of_mem _ hev)) s))
    (fun _ _ _ _ _ ev _ v _ hpre hem _ ih hevs' s hs =>
      (List.mem_append.mp hs).elim (fun hsp => hInv s (hpre s hsp))
        (fun hsr => (List.mem_cons.mp hsr).elim
          (fun heq => heq ▸ hEnv _ _ ev v hem)
          (ih (fun ev hev => hevs' ev (List.mem_cons_of_mem _ hev)) s)))
    hm hevs

private theorem stepNoAliceInitOrRecv_of_envMatchesM {m : UAMode} {interp' : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {s : Step}
    {ev : EnvEvent} {vis : List VisEntry} {alice : Participant}
    (hem : EnvMatchesM m interp' r S g tr s ev vis) : StepNoAliceInitOrRecv alice s := by
  have hf := envMatchesM_to_full hem
  cases ev with
  | leak _ _ => exact stepNoAliceInitOrRecv_of_leak hf.2.1
  | breakDH | breakKEM =>
    rcases hf with ⟨rfl, -⟩
    exact ⟨⟨fun _ _ _ _ => nofun, fun _ _ _ _ _ _ => nofun⟩,
      fun _ _ _ _ => nofun, fun _ _ _ _ _ => nofun⟩
  | invertDH _ _ | invertKEM _ _ =>
    rcases hf with ⟨_, rfl, -⟩
    exact ⟨⟨fun _ _ _ _ => nofun, fun _ _ _ _ _ _ => nofun⟩,
      fun _ _ _ _ => nofun, fun _ _ _ _ _ => nofun⟩
  | registerCorrupt _ _ => exact hf.elim

theorem matchesEventsM_noStart_alice {m : UAMode} {interp' : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} (_hwf : ProtocolSetupWF r)
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {evs : List CliEvent} {vis : List VisEntry}
    (hm : MatchesEventsAtM m interp' r S g initIds tr ss evs vis)
    (hevs : ∀ ev, .run ev ∈ evs →
      (∀ p d, ev.cmd ≠ .init p d) ∧
      (ev.party = r.alice → ∀ p, ev.cmd = .recv p → ev.input.head? = some wireWhisperTag)) :
    ∀ s ∈ ss, StepNoStartFor r.alice s :=
  matchesEventsAtM_forall_steps (fun _ h => (stepNoAliceInitOrRecv_of_invisible h).1)
    (fun _ _ s₀ ev _ hrm ⟨hno_init, hwhisper⟩ => by
      obtain ⟨_, hparty, hfits, _, hok, _, hvis, inp, drs, outs, hvis_eq, hbme, _, _, _, _⟩ := hrm
      refine ⟨fun b idIdx regB bh heq => ?_, fun a kh regA mh pqIdx spqrIdx heq => ?_⟩
      · subst heq
        cases hcmd : ev.cmd with
        | init p d => exact hno_init p d hcmd
        | send _ | recv _ | keygen _ _ => rw [hcmd] at hfits; cases hfits
      · subst heq; simp only [Step.party?, Option.some.injEq] at hparty
        cases hcmd : ev.cmd with
        | init p d => exact hno_init p d hcmd
        | send _ | keygen _ _ => rw [hcmd] at hfits; cases hfits
        | recv p =>
          have hhead := hwhisper hparty.symm p hcmd
          rw [hvis] at hvis_eq; unfold stepView at hvis_eq
          simp only [hok, ↓reduceIte, bobVis, List.cons_append, List.cons.injEq] at hvis_eq
          rw [← hvis_eq.1] at hbme
          have ⟨q, hq⟩ : ∃ q, parsePreKeyWire ev.input = some q := by
            have hprm := hbme.2; dsimp only [PreKeyRecvOpkMatches] at hprm
            split at hprm <;> (first | exact hprm.elim | (obtain ⟨⟨q, hq, _⟩, _⟩ := hprm; exact ⟨q, hq⟩))
          rcases hinp : ev.input with _ | ⟨hd, tl⟩
          · simp [hinp] at hhead
          · simp only [hinp, List.head?_cons, Option.some.injEq] at hhead; subst hhead
            rw [hinp] at hq
            have hne : wireWhisperTag ≠ _root_.DY.Libsignal.PQXDH.Refinement.wirePrekeyTag := by decide
            simp [parsePreKeyWire, hne] at hq)
    (fun _ _ _ _ hem => (stepNoAliceInitOrRecv_of_envMatchesM hem).1) hm hevs

theorem matchesEventsM_noAliceInitOrRecv {m : UAMode} {interp' : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {evs : List CliEvent} {vis : List VisEntry}
    (hm : MatchesEventsAtM m interp' r S g initIds tr ss evs vis)
    (hevs : ∀ ev, .run ev ∈ evs →
      (∀ p d, ev.cmd ≠ .init p d) ∧
      (ev.party = r.alice → ∀ p out, ev.cmd = .recv p → ev.exit ≠ some (0, out))) :
    ∀ s ∈ ss, StepNoAliceInitOrRecv r.alice s :=
  matchesEventsAtM_forall_steps (fun _ => stepNoAliceInitOrRecv_of_invisible)
    (fun _ _ _ ev _ hrm ⟨hno_init, hno_recv⟩ => by
      obtain ⟨_, hparty, hfits, _, _, ⟨out, hexit⟩, _⟩ := hrm
      refine ⟨⟨fun b idIdx regB bh heq => ?_, fun a kh regA mh pqIdx spqrIdx heq => ?_⟩,
        fun stateIdx msgIdx pqIdx spqrIdx heq => ?_,
        fun stateIdx msgIdx k pqIdx spqrIdx heq => ?_⟩ <;>
        (subst heq; cases hcmd : ev.cmd with
          | init p d => exact hno_init p d hcmd
          | send _ | keygen _ _ => rw [hcmd] at hfits; cases hfits
          | recv p =>
            first
            | (rw [hcmd] at hfits; cases hfits; done)
            | (simp only [Step.party?, Option.some.injEq] at hparty
               exact hno_recv hparty.symm p out hcmd hexit)))
    (fun _ _ _ _ => stepNoAliceInitOrRecv_of_envMatchesM) hm hevs

theorem matchesEventsAtM_split {m : UAMode} {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} (more : List CliEvent) :
    ∀ (evs : List CliEvent) {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
      {vis : List VisEntry},
      MatchesEventsAtM m interp r S g initIds tr ss (evs ++ more) vis →
      ∃ ss₁ ss₂ vis₁ vis₂, ss = ss₁ ++ ss₂ ∧ vis = vis₁ ++ vis₂ ∧
        MatchesEventsAtM m interp r S g initIds tr ss₁ evs vis₁ ∧
        MatchesEventsAtM m interp r S g (evs.foldl stepBundleIds initIds) (runSteps ss₁ tr)
          ss₂ more vis₂
  | [], _, _, _, _, h => ⟨[], _, [], _, rfl, rfl, matchesEventsAtM_nil (by simp), h⟩
  | _ :: evs, _, _, _, _, h => by
    rw [List.cons_append] at h
    rcases matchesEventsAtM_cases h with ⟨hE, _, _⟩ |
      ⟨pre, s, _, _, _, v, _, rfl, hE, rfl, hpre, hrm, hrest⟩ |
      ⟨pre, _, _, _, rfl, hE, hpre, hrej, hrest⟩ |
      ⟨pre, s, _, _, _, v, _, rfl, hE, rfl, hpre, hem, hrest⟩
    · cases hE
    · injection hE with he hevs; subst he hevs
      obtain ⟨a, b, c, d, rfl, rfl, hm₁, hm₂⟩ := matchesEventsAtM_split more evs hrest
      exact ⟨pre ++ s :: a, b, v ++ c, d, by simp, by simp, matchesEventsAtM_run1 hpre hrm hm₁,
        by simpa [runSteps_append, runSteps, stepBundleIds_run_of_runMatches hrm] using hm₂⟩
    · injection hE with he hevs; subst he hevs
      obtain ⟨a, b, c, d, rfl, rfl, hm₁, hm₂⟩ := matchesEventsAtM_split more evs hrest
      exact ⟨pre ++ a, b, c, d, by simp, rfl, matchesEventsAtM_run0 hpre hrej hm₁,
        by simpa [runSteps_append, stepBundleIds_run_of_runRejected hrej] using hm₂⟩
    · injection hE with he hevs; subst he hevs
      obtain ⟨a, b, c, d, rfl, rfl, hm₁, hm₂⟩ := matchesEventsAtM_split more evs hrest
      exact ⟨pre ++ s :: a, b, v ++ c, d, by simp, by simp, matchesEventsAtM_env hpre hem hm₁,
        by simpa [runSteps_append, runSteps, stepBundleIds] using hm₂⟩

theorem matchesEventsM_split {m : UAMode} {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} (more : List CliEvent) (evs : List CliEvent)
    {tr : ExecTrace} {ss : List Step} {vis : List VisEntry}
    (h : MatchesEventsM m interp r S g tr ss (evs ++ more) vis) :
    ∃ ss₁ ss₂ vis₁ vis₂, ss = ss₁ ++ ss₂ ∧ vis = vis₁ ++ vis₂ ∧
      MatchesEventsM m interp r S g tr ss₁ evs vis₁ ∧
      MatchesEventsAtM m interp r S g (activeBundleIds evs) (runSteps ss₁ tr) ss₂ more vis₂ :=
  matchesEventsAtM_split more evs h

private theorem stepsWF_suffix : ∀ (a b : List Step) {tr : ExecTrace},
    StepsWF (a ++ b) tr → StepsWF b (runSteps a tr)
  | [], _, _, h => h
  | _ :: xs, b, _, h => stepsWF_suffix xs b h.2.2

theorem alicePendingKeysOn_of_matchesEventsM {m : UAMode} {interp' : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {ss₁ ss₂ : List Step} {evs₂ : List CliEvent}
    {vis₂ : List VisEntry} {bk kct : HwBytes} (_hwf : ProtocolSetupWF r)
    (hrun : ModelRunWF r (ss₁ ++ ss₂))
    (hm : MatchesEventsAtM m interp' r S g initIds (runTrace r ss₁) ss₂ evs₂ vis₂)
    (hevs : ∀ ev, .run ev ∈ evs₂ →
      (∀ p d, ev.cmd ≠ .init p d) ∧
      (ev.party = r.alice → ∀ p out, ev.cmd = .recv p → ev.exit ≠ some (0, out)))
    (hap : AlicePendingKeysOn interp' S g r.alice (runTrace r ss₁) bk kct) :
    AlicePendingKeysOn interp' S g r.alice (runTrace r (ss₁ ++ ss₂)) bk kct := by
  have hReach₁ := modelRunWF_reachable (modelRunWF_of_append hrun)
  have hno := matchesEventsM_noAliceInitOrRecv hm hevs
  rw [runTrace_append]
  exact alicePendingKeysOn_ext (handshakeSessionValid_reachable hReach₁)
    (stepsWF_le ss₂ (runTrace r ss₁))
    (newBobSinfo_runSteps_ua ss₂ hReach₁ (stepsWF_suffix ss₁ ss₂ hrun.2.2.1) (fun s hs => (hno s hs).1))
    (noNewRecvMK_runSteps ss₂ ⟨Nat.le_refl _, fun _ h1 h2 => absurd h1 (Nat.not_le_of_gt h2)⟩ hno) hap

private theorem aliceNotPendingOn_of_noStart {r : ProtocolSetup} {ss₁ ss₂ : List Step}
    (hrun : ModelRunWF r (ss₁ ++ ss₂)) (hno : ∀ s ∈ ss₂, StepNoStartFor r.alice s)
    (hnp : AliceNotPendingOn r.alice (runTrace r ss₁)) :
    AliceNotPendingOn r.alice (runTrace r (ss₁ ++ ss₂)) := by
  have hReach₁ := modelRunWF_reachable (modelRunWF_of_append hrun)
  rw [runTrace_append]
  exact aliceNotPendingOn_ext (handshakeSessionValid_reachable hReach₁)
    (stepsWF_le ss₂ (runTrace r ss₁))
    (newBobSinfo_runSteps_ua ss₂ hReach₁ (stepsWF_suffix ss₁ ss₂ hrun.2.2.1) hno)
    (noNewHs_runSteps ss₂ ⟨Nat.le_refl _, fun _ h1 h2 => absurd h1 (Nat.not_le_of_gt h2)⟩ hno) hnp

theorem aliceNotPendingOn_of_matchesEventsM {m : UAMode} {interp' : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {ss₁ ss₂ : List Step} {evs₂ : List CliEvent}
    {vis₂ : List VisEntry} (hwf : ProtocolSetupWF r) (hrun : ModelRunWF r (ss₁ ++ ss₂))
    (hm : MatchesEventsAtM m interp' r S g initIds (runTrace r ss₁) ss₂ evs₂ vis₂)
    (hevs : ∀ ev, .run ev ∈ evs₂ →
      (∀ p d, ev.cmd ≠ .init p d) ∧
      (ev.party = r.alice → ∀ p, ev.cmd = .recv p → ev.input.head? = some wireWhisperTag))
    (hnp : AliceNotPendingOn r.alice (runTrace r ss₁)) :
    AliceNotPendingOn r.alice (runTrace r (ss₁ ++ ss₂)) :=
  aliceNotPendingOn_of_noStart hrun (matchesEventsM_noStart_alice hwf hm hevs) hnp

private theorem explainsM_append_split {m : UAMode} {interp' : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}
    {vis : List VisEntry} {evs₁ evs₂ : List CliEvent}
    (hex : ExplainsM m interp' r S g ss vis (evs₁ ++ evs₂))
    (hnrc : ¬ ReadCollisionCliM m interp' r S g ss (evs₁ ++ evs₂)) :
    ∃ ss₁ ss₂ vis₁ vis₂, ss = ss₁ ++ ss₂ ∧ vis = vis₁ ++ vis₂ ∧
      ModelRunWF r (ss₁ ++ ss₂) ∧
      ExplainsM m interp' r S g ss₁ vis₁ evs₁ ∧
      ¬ ReadCollisionCliM m interp' r S g ss₁ evs₁ ∧
      MatchesEventsAtM m interp' r S g (activeBundleIds evs₁) (runTrace r ss₁) ss₂ evs₂ vis₂ := by
  obtain ⟨hc, hg, hrun, hm⟩ := explainsM_iff.mp hex
  obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hm₁, hm₂⟩ := matchesEventsM_split evs₂ evs₁ hm
  exact ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hrun,
    explainsM_iff.mpr ⟨hc, ghostWF_of_append hg, modelRunWF_of_append hrun, hm₁⟩,
    fun hrc => hnrc (readCollisionCliM_append ss₂ evs₂ hrc), hm₂⟩

theorem alicePendingKeysOn_of_explainsM_append {m : UAMode} {interp' : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}
    {vis : List VisEntry} {evs₁ evs₂ : List CliEvent} {bk kct : HwBytes}
    (hwf : ProtocolSetupWF r) (hex : ExplainsM m interp' r S g ss vis (evs₁ ++ evs₂))
    (hnrc : ¬ ReadCollisionCliM m interp' r S g ss (evs₁ ++ evs₂))
    (hevs : ∀ ev, .run ev ∈ evs₂ →
      (∀ p d, ev.cmd ≠ .init p d) ∧
      (ev.party = r.alice → ∀ p out, ev.cmd = .recv p → ev.exit ≠ some (0, out)))
    (hpre : ∀ ss₁ vis₁, ExplainsM m interp' r S g ss₁ vis₁ evs₁ →
      ¬ ReadCollisionCliM m interp' r S g ss₁ evs₁ →
      AlicePendingKeysOn interp' S g r.alice (runTrace r ss₁) bk kct) :
    AlicePendingKeysOn interp' S g r.alice (runTrace r ss) bk kct := by
  obtain ⟨ss₁, ss₂, vis₁, _, rfl, _, hrun, hex₁, hnrc₁, hm₂⟩ := explainsM_append_split hex hnrc
  exact alicePendingKeysOn_of_matchesEventsM hwf hrun hm₂ hevs (hpre ss₁ vis₁ hex₁ hnrc₁)

theorem aliceNotPendingOn_of_explainsM_append {m : UAMode} {interp' : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}
    {vis : List VisEntry} {evs₁ evs₂ : List CliEvent}
    (hwf : ProtocolSetupWF r) (hex : ExplainsM m interp' r S g ss vis (evs₁ ++ evs₂))
    (hnrc : ¬ ReadCollisionCliM m interp' r S g ss (evs₁ ++ evs₂))
    (hevs : ∀ ev, .run ev ∈ evs₂ →
      (∀ p d, ev.cmd ≠ .init p d) ∧
      (ev.party = r.alice → ∀ p, ev.cmd = .recv p → ev.input.head? = some wireWhisperTag))
    (hpre : ∀ ss₁ vis₁, ExplainsM m interp' r S g ss₁ vis₁ evs₁ →
      ¬ ReadCollisionCliM m interp' r S g ss₁ evs₁ →
      AliceNotPendingOn r.alice (runTrace r ss₁)) :
    AliceNotPendingOn r.alice (runTrace r ss) := by
  obtain ⟨ss₁, ss₂, vis₁, _, rfl, _, hrun, hex₁, hnrc₁, hm₂⟩ := explainsM_append_split hex hnrc
  exact aliceNotPendingOn_of_matchesEventsM hwf hrun hm₂ hevs (hpre ss₁ vis₁ hex₁ hnrc₁)

theorem aliceRecordPendingInSession_of_explainsM_append {m : UAMode} {interp' : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}
    {vis : List VisEntry} {evs₁ evs₂ : List CliEvent}
    {records₁ records₂ : Participant → Option HwBytes}
    (hwf : ProtocolSetupWF r) (hex : ExplainsM m interp' r S g ss vis (evs₁ ++ evs₂))
    (hnrc : ¬ ReadCollisionCliM m interp' r S g ss (evs₁ ++ evs₂))
    (hevs : ∀ ev, .run ev ∈ evs₂ →
      (∀ p d, ev.cmd ≠ .init p d) ∧
      (ev.party = r.alice → ∀ p out, ev.cmd = .recv p → ev.exit ≠ some (0, out)))
    (hrec_eq : records₂ r.alice = records₁ r.alice)
    (hpre : ∀ ss₁ vis₁, ExplainsM m interp' r S g ss₁ vis₁ evs₁ →
      ¬ ReadCollisionCliM m interp' r S g ss₁ evs₁ →
      AliceRecordPendingInSession interp' r S g (runTrace r ss₁) records₁ (activeBundleIds evs₁)) :
    AliceRecordPendingInSession interp' r S g (runTrace r ss) records₂
      (activeBundleIds (evs₁ ++ evs₂)) := by
  obtain ⟨ss₁, ss₂, vis₁, _, rfl, _, hrun, hex₁, hnrc₁, hm₂⟩ := explainsM_append_split hex hnrc
  have hap₁ := hpre ss₁ vis₁ hex₁ hnrc₁
  rw [activeBundleIds_append_of_no_init fun ev hev => (hevs ev hev).1]
  have hno := matchesEventsM_noAliceInitOrRecv hm₂ hevs
  intro rec sess hrec₂ hcan
  obtain ⟨hsome₁, hnone₁⟩ := hap₁ rec sess (hrec_eq ▸ hrec₂) hcan
  exact ⟨fun items kpk hp hk =>
      let ⟨hids, hap_k⟩ := hsome₁ items kpk hp hk
      ⟨hids, alicePendingKeysOn_of_matchesEventsM hwf hrun hm₂ hevs hap_k⟩,
    fun hp_none => aliceNotPendingOn_of_noStart hrun (fun s hs => (hno s hs).1) (hnone₁ hp_none)⟩

theorem aliceRecordPendingInSession_of_no_record {interp' : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    {records : Participant → Option HwBytes} {initIds : Option BundlePreKeyIds}
    (hnone : records r.alice = none) :
    AliceRecordPendingInSession interp' r S g tr records initIds := fun _ _ hrec _ => by
  rw [hnone] at hrec; cases hrec

theorem aliceRecordPendingInSession_of_not_pending {interp' : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    {records : Participant → Option HwBytes} {initIds : Option BundlePreKeyIds}
    (hnone : ∀ rec sess, records r.alice = some rec →
      slots_RecordCanonical_Q slots_NonEmptyV1Q rec sess → sess.pendingPreKey = none)
    (hnp : AliceNotPendingOn r.alice tr) :
    AliceRecordPendingInSession interp' r S g tr records initIds := fun rec sess hrec hcan =>
  ⟨fun _ _ hp _ => (by rw [hnone rec sess hrec hcan] at hp; cases hp), fun _ => hnp⟩

/-! ## Initial `AlicePendingKeysOn` at `aliceStart` -/

private theorem le_iniAliceStartTr (tr : ExecTrace) (a b : Participant) (o : AliceHandshakeOut) :
    tr ≤ iniAliceStartTr tr a b o := by
  unfold iniAliceStartTr; dsimp only
  repeat (first | exact Trace.append_le _ _ | refine Trace.le_trans _ _ _ ?_ (Trace.append_le _ _))

local macro "at?_tr9_tac" : tactic =>
  `(tactic| (dsimp only [iniAliceStartTr]
             repeat (rw [at?_append_of_lt _ _ (by simp only [length_append_entry]; omega)])
             rw [at?_append_eq' _ _ (by simp [length_append_entry])]; rfl))

/-- Every `TRState` stored in `iniAliceStartTr tr a b o` at an index `j ≥ tr.length` is the new
state `iniAliceStartState tr b o` of `a` at `tr.length + 8`. -/
theorem trSt_iniAliceStartTr {tr : ExecTrace} {a b p : Participant} {o : AliceHandshakeOut}
    {j : Nat} {st : TRState} (hj : tr.length ≤ j)
    (hat : ((iniAliceStartTr tr a b o).at? j : Option TRStEntry) = some ⟨⟨p, st⟩⟩) :
    j = tr.length + 8 ∧ p = a ∧ st = iniAliceStartState tr b o := by
  have hj_lt := bks_lt_length_of_at? hat
  have hlen := Symbolic.Swarm.CREF.length_iniAliceStartTr tr a b o
  by_cases hj8 : j = tr.length + 8
  · subst hj8
    have hat8 : ((iniAliceStartTr tr a b o).at? (tr.length + 8) : Option TRStEntry) =
        some ⟨⟨a, iniAliceStartState tr b o⟩⟩ := by at?_tr9_tac
    rw [hat8] at hat; injection hat with h1; injection h1 with h2
    exact ⟨rfl, (congrArg LocalState.participant h2).symm, (congrArg LocalState.state h2).symm⟩
  · exfalso
    have hn (k : Nat) (hk : k < 8) :
        ((iniAliceStartTr tr a b o).at? (tr.length + k) : Option TRStEntry) = none := by
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _
      all_goals first | omega | at?_tr9_tac
    rw [show j = tr.length + (j - tr.length) by omega, hn (j - tr.length) (by omega)] at hat
    cases hat

private theorem getEv_of_at? {Ev : Type}
    [ExecTraceTypes.Has (_root_.DY.ProtocolEvent.ExecEntryT Ev)] {tr : ExecTrace} (k : Nat)
    (v : Option (_root_.DY.ProtocolEvent.ExecEntryT Ev))
    (hk : (tr.at? k : Option (_root_.DY.ProtocolEvent.ExecEntryT Ev)) = v) :
    tr.getEventAt Ev k = v.map (·.ev) := by cases v <;> simp [_root_.DY.Trace.getEventAt_eq_1, hk]

private theorem sid_fresh_lt_absurd {tr : ExecTrace} {b : Participant} {o : AliceHandshakeOut}
    {a : Participant} {i t : Nat} {rk : Bytes} (hi : i < tr.length) (hti : t < i)
    (hsid : ((iniAliceStartState tr b o).sessionInfo a).sid = concat (dhPk (randTerm t 32)) rk) :
    False := by
  have ht_eq := (mkRand_inj (dhPk_inj (concat_inj hsid).1)).1; omega

/-- `pendingPreKey` of the snapshot stored by `iniAliceStartTr` is `some (o.ek, o.ct)`. -/
theorem pendingPreKey_iniAliceStartTr {tr : ExecTrace} (hv : HandshakeSessionValid tr)
    (a b : Participant) (o : AliceHandshakeOut) :
    pendingPreKey (iniAliceStartTr tr a b o) (tr.length + 8) = some (o.ek, o.ct) := by
  set tr' := iniAliceStartTr tr a b o
  set stA := iniAliceStartState tr b o
  have hat8 : (tr'.at? (tr.length + 8) : Option TRStEntry) = some ⟨⟨a, stA⟩⟩ := by
    unfold tr'; at?_tr9_tac
  have hdec_false : sessionHasDecrypted tr' (stA.sessionInfo a) (tr.length + 8) = false := by
    unfold sessionHasDecrypted; rw [List.any_eq_false]; intro j hj_range
    have hj_lt8 := List.mem_range.mp hj_range
    by_cases hj_tr : j < tr.length
    · rw [bks_getEventAt_of_le TREvent (le_iniAliceStartTr tr a b o) hj_tr]
      rcases hev : tr.getEventAt TREvent j with _ | ev_tr
      · simp
      · cases ev_tr with
        | MessageKey s' dir seed salt n rIdx par =>
          cases dir <;> try simp
          intro hs_eq
          obtain ⟨t, _, htj, hsid⟩ := (hv.mkRecv j s' seed salt n rIdx par hev).1 (by rw [hs_eq]; rfl)
          exact sid_fresh_lt_absurd hj_tr htj (hs_eq ▸ hsid)
        | _ => simp
    · rw [show j = tr.length + (j - tr.length) by omega]
      rcases hjk : j - tr.length with _ | _ | _ | _ | _ | _ | _ | _ | _
      all_goals first
        | omega
        | (rw [getEv_of_at? (Ev := TREvent) _ none (by unfold tr'; at?_tr9_tac)]; simp)
        | (rw [getEv_of_at? (Ev := TREvent) _
            (some ⟨.InitSession a b (dhPk (randTerm (tr.length + 2) 32)) o.spk⟩)
            (by unfold tr'; at?_tr9_tac)]; simp)
  rw [pendingPreKey_eq_ppkOf hat8, hdec_false]; simp only [Bool.false_eq_true, ↓reduceIte]; unfold ppkOf
  rw [Symbolic.Swarm.CREF.length_iniAliceStartTr tr a b o]
  have hrange : List.range (tr.length + 9) = List.range tr.length ++ List.range' tr.length 9 := by
    rw [List.range_eq_range', List.range_eq_range', ← List.range'_append_1]; simp
  rw [hrange, List.findSome?_append]
  rw [show (List.range tr.length).findSome? _ = none from by
    rw [List.findSome?_eq_none_iff]; intro i hi
    have hilt := List.mem_range.mp hi
    rw [bks_getEventAt_of_le ComposedEvent (le_iniAliceStartTr tr a b o) hilt]
    rcases hev : tr.getEventAt ComposedEvent i with _ | ⟨s', d⟩
    · rfl
    · dsimp only; by_cases hs : s' = stA.sessionInfo a
      · obtain ⟨t, _, hti, hsid⟩ := (hv.hs i s' d hev).2.1 (by rw [hs]; rfl)
        exact False.elim (sid_fresh_lt_absurd hilt hti (hs ▸ hsid))
      · simp [hs], Option.none_or]
  have hc_none (k : Nat) (hk : k < 7) : tr'.getEventAt ComposedEvent (tr.length + k) = none := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _
    all_goals first | omega | exact getEv_of_at? (Ev := ComposedEvent) _ none (by unfold tr'; at?_tr9_tac)
  have hpq5 : tr'.getEventAt PQXDHEvent (tr.length + 5) =
      some (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys) :=
    (Symbolic.Swarm.CREF.getEventAt_pq_iniAliceStartTr tr a b o).2.2.2.2.2.1
  have hc7 : tr'.getEventAt ComposedEvent (tr.length + 7) =
      some (.HandshakeSession (stA.sessionInfo a) (tr.length + 5)) :=
    getEv_of_at? (Ev := ComposedEvent) _ (some (CEvE (.HandshakeSession (stA.sessionInfo a) (tr.length + 5))))
      (by unfold tr'; at?_tr9_tac)
  have hc0 : tr'.getEventAt ComposedEvent tr.length = none := by simpa using hc_none 0 (by decide)
  change ([tr.length, tr.length + 1, tr.length + 2, tr.length + 3, tr.length + 4,
    tr.length + 5, tr.length + 6, tr.length + 7, tr.length + 8].findSome? _) = some (o.ek, o.ct)
  simp only [List.findSome?_cons, hc0, hc_none 1 (by decide), hc_none 2 (by decide),
    hc_none 3 (by decide), hc_none 4 (by decide), hc_none 5 (by decide),
    hc_none 6 (by decide), hc7, ↓reduceIte, hpq5]

/-- `AlicePendingKeysOn` holds immediately after `iniAliceStartTr`. -/
theorem alicePendingKeysOn_iniAliceStartTr {interp' : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {a b : Participant}
    (o : AliceHandshakeOut) (hv : HandshakeSessionValid tr)
    (hrole : ∀ (i : Nat) (st : TRState), (tr.at? i : Option TRStEntry) = some ⟨⟨a, st⟩⟩ →
      st.initiator = true) :
    AlicePendingKeysOn interp' S g a (iniAliceStartTr tr a b o)
      (ecKey (gamma interp' S g o.ek)) (kyberKey (gamma interp' S g o.ct)) := by
  set tr' := iniAliceStartTr tr a b o
  have hat8 : (tr'.at? (tr.length + 8) : Option TRStEntry) =
      some ⟨⟨a, iniAliceStartState tr b o⟩⟩ := by unfold tr'; at?_tr9_tac
  intro k st hst hcur
  have hat := bks_stored_of_getLocalState hst
  by_cases hk : k < tr.length
  · rw [at?_of_le_lt (le_iniAliceStartTr tr a b o) hk] at hat
    rw [isCurrentSnapshot_false_of_later (at?_le_some (le_iniAliceStartTr tr a b o) hat) hat8
      (by omega) (by rw [hrole k st hat]; rfl)] at hcur
    cases hcur
  · obtain ⟨rfl, _, _⟩ := trSt_iniAliceStartTr (Nat.le_of_not_lt hk) hat
    exact ⟨o.ek, o.ct, pendingPreKey_iniAliceStartTr hv a b o, rfl, rfl⟩

/-- Any succeeding `Step.aliceStart` step produces `iniAliceStartTr` on an `aliceOut` whose
`pqpk` was read from `bh.pqpk` on `tr`. -/
theorem aliceStart_ok_eq_iniAliceStartTr {tr : ExecTrace} {a b : Participant}
    {idStateIdx regIdxB : Nat} {bh : BundleHandles}
    (hok : (Step.aliceStart a b idStateIdx regIdxB bh).ok tr = true) :
    ∃ ikA ikB spk pqpk opk,
      NetMsgAt pqpk bh.pqpk tr ∧
      (Step.aliceStart a b idStateIdx regIdxB bh).next tr =
        iniAliceStartTr tr a b (aliceOut tr ikA ikB spk pqpk opk) := by
  have hP : tr.length + 7 ≤
      ((_root_.DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh).run tr).2.val.length →
      ∃ ikA ikB spk pqpk opk, NetMsgAt pqpk bh.pqpk tr ∧
        ((_root_.DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh).run tr).2.val =
          iniAliceStartTr tr a b (aliceOut tr ikA ikB spk pqpk opk) := by
    sym_zeta_simp [_root_.DY.Libsignal.Composed.aliceStart_eq_inline]
    refine bind_aliceHandshake_at (Inv := fun t => tr.length + 7 ≤ t.length →
      ∃ ikA ikB spk pqpk opk, NetMsgAt pqpk bh.pqpk tr ∧
        t = iniAliceStartTr tr a b (aliceOut tr ikA ikB spk pqpk opk))
      a b idStateIdx regIdxB bh tr (fun h => by omega)
      (fun h => by simp only [length_append_entry] at h; omega) ?_
    intro ikA ikB _ spk _ pqpk _ opk _ _ _ _ _ hpq _ _ _ _ _ _ _
    refine ⟨ikA, ikB, spk, pqpk, opk, hpq, ?_⟩
    simp only [genRand_eq_1, sendMessage_eq_1, traceLength, logEvent_eq_1, storeLocalState_eq_1,
      storeGlobalState_eq_1, _root_.DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk,
      Traceful.run_pure, length_append_entry, Nat.add_assoc, iniAliceStartTr,
      iniAliceStartState]; rfl
  refine hP ?_
  have hsome : ((_root_.DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh).run tr).1.isSome =
      true := hok
  sym_zeta_simp [_root_.DY.Libsignal.Composed.aliceStart_eq_inline] at hsome ⊢
  rw [run_bind_fst] at hsome
  rcases hhs : ((_root_.DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB bh).run tr).1 with
    _ | w
  · rw [hhs] at hsome; cases hsome
  · rw [run_bind_snd, hhs]
    have hle := Trace.length_le _ _
      ((_root_.DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB bh).run tr).2.property
    dsimp only
    simp only [genRand_eq_1, sendMessage_eq_1, traceLength, logEvent_eq_1, storeLocalState_eq_1,
      storeGlobalState_eq_1, _root_.DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk,
      Traceful.run_pure, length_append_entry]
    omega

end Symbolic.Proofs.Swarm.UA.PendingPreKey
