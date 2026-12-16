/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SpecLemmas.ModelProofDefs
public import Symbolic.Proofs.DyWP.ComposedWP -- proof-setup: allow-public-import
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Tests.ModelNonVacuity -- shake: keep
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.PersistentGlobalState

/-!
# Shared `Runs` Combinators and Reachability Helpers for `DY.Libsignal.Composed`

Defines symbolic step-execution (`Runs`) combinators, reachability preservation lemmas, and
key-schedule agreement lemmas for `DY.Libsignal.Composed`, covering handshakes with and without
a one-time prekey.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Shared.Composed.Runs

namespace ComposedRuns

open DY DY.DiffieHellman DY.PQKem DY.Libsignal.PQXDH

variable [DY.Libsignal.PQXDH.HasExecTrace]

@[expose] def rnd (t n : Nat) : Bytes :=
  BytesView.pack (SubF := Random.Random) { timestamp := t, size := n }

@[expose] def aliceOutOpt (tr : ExecTrace) (ikA ikBPk spkPk pqPk : Bytes)
    (opkPk : Option Bytes) : AliceHandshakeOut :=
  let ek := rnd tr.length 32
  let e := rnd (tr.length + 1) 32
  { ikA := dhPk ikA, ikB := ikBPk, spk := spkPk, pqpk := pqPk, opk := opkPk, ek := dhPk ek,
    ct := (aliceAgreement ikA ek ikBPk spkPk pqPk opkPk e).1,
    keys := (aliceAgreement ikA ek ikBPk spkPk pqPk opkPk e).2 }

abbrev aliceOut (tr : ExecTrace) (ikA ikBPk spkPk pqPk : Bytes) : AliceHandshakeOut :=
  aliceOutOpt tr ikA ikBPk spkPk pqPk none

@[expose] def bobOutOpt (ikB spk pqsk : Bytes) (opkSk : Option Bytes) (ikAPk ek ct : Bytes)
    (keys : HandshakeKeys) : BobHandshakeOut :=
  { ikB := dhPk ikB, ikA := ikAPk, spk := dhPk spk, pqpk := kemPk pqsk,
    opk := opkSk.map dhPk, ek, ct, spkSk := spk, keys }

abbrev bobOut (ikB spk pqsk ikAPk ek ct : Bytes) (keys : HandshakeKeys) : BobHandshakeOut :=
  bobOutOpt ikB spk pqsk none ikAPk ek ct keys

end ComposedRuns

section

open DY DY.Comparse DY.DiffieHellman DY.PQKem DY.Libsignal DY.Libsignal.Composed
open TripleRatchet (RecvChain SessionInfo KeyDir KeyComponent hmac kdfCk
  createChain x25519LowOrder computeMac messageVersion maxReceiverChains u32Max
  consumeMessageKey findRecvChain setRecvChain recvChainFor TRState TREvent TRSignalMsg
  spqrA2B spqrB2A trMsgKeys trHonestWireMsg parseTrSignalMsg)
open PQXDH (PQXDHState PQXDHEvent KeyKind HandshakeKeys BundleHandles BobKeyHandles
  PreKeyMsgHandles serializedIk AliceHandshakeOut BobHandshakeOut aliceAgreement bobAgreement
  pqxdhKdf pqxdhIkm agree isCanonicalKey encodeEC encodeKEM errToOption)
open Symbolic.Proofs.DyWP.ComposedWP (append_len at?_mono evIdxOf evIdxOf_append_ev_false
  isCurrentSnapshot_append_non_st isCurrentSnapshot_append_self isCurrentSnapshot_append_st_ne)

/-! ## Running transitions step by step -/

/-- A random value (defeq to DyLean's `makeRand`). -/
@[expose] def rnd (t n : Nat) : Bytes :=
  BytesView.pack (SubF := Random.Random) { timestamp := t, size := n }

/-- `x` run on `tr` returns `a` and leaves `tr'`. -/
@[expose] def Runs {α : Type} (x : Traceful α) (tr : ExecTrace) (a : α) (tr' : ExecTrace) : Prop :=
  (x.run tr).1 = some a ∧ (x.run tr).2.val = tr'

theorem runs_cast {α : Type} {x : Traceful α} {tr t1 t2 : ExecTrace} {a1 a2 : α}
    (h : Runs x tr a1 t1) (ha : a1 = a2) (ht : t1 = t2) : Runs x tr a2 t2 :=
  ha ▸ ht ▸ h

theorem Runs.bind {α β : Type} {x : Traceful α} {f : α → Traceful β} {tr tr1 tr2 : ExecTrace}
    {a : α} {b : β} (h1 : Runs x tr a tr1) (h2 : Runs (f a) tr1 b tr2) :
    Runs (x >>= f) tr b tr2 := by
  obtain ⟨h1a, h1b⟩ := h1; obtain ⟨h2a, h2b⟩ := h2
  rcases hx : x.run tr with ⟨o, t, _⟩; rw [hx] at h1a h1b; cases h1a; cases h1b
  rcases hf : (f a).run t with ⟨o', t', _⟩; rw [hf] at h2a h2b; cases h2a; cases h2b
  refine ⟨?_, ?_⟩ <;> rw [Traceful.run_bind, hx] <;> dsimp only <;> rw [hf]

theorem Runs.pure {α : Type} (a : α) (tr : ExecTrace) : Runs (pure a : Traceful α) tr a tr := by
  unfold Runs; rw [Traceful.run_pure]; exact ⟨rfl, rfl⟩

theorem Runs.getEntry {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {i : Nat} {e : E}
    (h : tr.at? i = some e) : Runs (DY.getEntry i : Traceful E) tr e tr := by
  unfold Runs; rw [DY.getEntry_eq_1, Traceful.run_mk]; exact ⟨h, rfl⟩

private theorem Runs.appendEntry {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    Runs (DY.appendEntry e) tr tr.length (tr.append e) := by
  unfold Runs; rw [DY.appendEntry_eq_1, Traceful.run_mk]; exact ⟨rfl, rfl⟩

theorem Runs.guard {p : Prop} [Decidable p] (tr : ExecTrace) (h : p) :
    Runs (_root_.guard p : Traceful Unit) tr () tr := by
  simp only [_root_.guard, h, ↓reduceIte]; exact Runs.pure _ _

theorem Runs.requireTracePredicate {tr : ExecTrace} {p : ExecTrace → Bool} (h : p tr = true) :
    Runs (PQXDH.guardTrace p) tr () tr := by
  unfold Runs PQXDH.guardTrace; simp only [Traceful.run_mk, h, ↓reduceIte]; exact ⟨trivial, trivial⟩

theorem Runs.guardTrace {tr : ExecTrace} {p : ExecTrace → Bool} (h : p tr = true) :
    Runs (TripleRatchet.guardTrace p) tr () tr := by
  unfold Runs TripleRatchet.guardTrace; simp only [Traceful.run_mk, h, ↓reduceIte]; exact ⟨trivial, trivial⟩

theorem Runs.logEvent {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    (tr : ExecTrace) (ev : Ev) :
    Runs (ProtocolEvent.logEvent ev) tr () (tr.append (ProtocolEvent.ExecEntryT.mk ev)) := by
  rw [DY.ProtocolEvent.logEvent_eq_1]; exact Runs.bind (Runs.appendEntry tr _) (Runs.pure _ _)

theorem Runs.genRand (tr : ExecTrace) (n : Nat) :
    Runs (Random.genRand n) tr (rnd tr.length n) (tr.append (Random.ExecEntryT.mk n)) := by
  rw [DY.Random.genRand_eq_1]; exact Runs.bind (Runs.appendEntry tr _) (Runs.pure _ _)

abbrev RndE (n : Nat) : Random.ExecEntryT := Random.ExecEntryT.mk n
abbrev NetE (b : Bytes) : Network.ExecEntryT := Network.ExecEntryT.mk b
abbrev EvT (ev : TREvent) : ProtocolEvent.ExecEntryT TREvent := ProtocolEvent.ExecEntryT.mk ev
abbrev EvP (ev : PQXDHEvent) : ProtocolEvent.ExecEntryT PQXDHEvent := ProtocolEvent.ExecEntryT.mk ev
abbrev EvE (ev : PQXDHEvent) : ProtocolEvent.ExecEntryT PQXDHEvent := EvP ev
abbrev EvC (ev : ComposedEvent) : ProtocolEvent.ExecEntryT ComposedEvent := ProtocolEvent.ExecEntryT.mk ev

abbrev StT (me : Participant) (st : TRState) :=
  PersistentGlobalState.State.ExecEntryT.mk
    ({ participant := me, state := st } : PersistentLocalState.LocalState TRState)

abbrev StP (me : Participant) (st : PQXDHState) :=
  PersistentGlobalState.State.ExecEntryT.mk
    ({ participant := me, state := st } : PersistentLocalState.LocalState PQXDHState)
abbrev StE (me : Participant) (st : PQXDHState) := StP me st

theorem Runs.sendMessage (tr : ExecTrace) (b : Bytes) :
    Runs (Network.sendMessage b) tr tr.length (tr.append (NetE b)) := by
  rw [DY.Network.sendMessage_eq_1]; exact Runs.appendEntry _ _

theorem Runs.receiveMessage {tr : ExecTrace} {h : Nat} {b : Bytes}
    (hb : tr.at? h = some (NetE b)) : Runs (Network.receiveMessage h) tr b tr := by
  rw [DY.Network.receiveMessage_eq_1]; exact Runs.bind (Runs.getEntry hb) (Runs.pure _ _)

theorem Runs.traceLength (tr : ExecTrace) : Runs TripleRatchet.traceLength tr tr.length tr := by
  unfold Runs TripleRatchet.traceLength; rw [Traceful.run_mk]; exact ⟨rfl, rfl⟩

private theorem runs_getLocal {S : Type} [ExecTraceTypes.Has (PersistentLocalState.State.ExecEntryT S)]
    {tr : ExecTrace} {me : Participant} {h : Nat} {st : S}
    (hst : tr.at? h = some (PersistentGlobalState.State.ExecEntryT.mk
      ({ participant := me, state := st } : PersistentLocalState.LocalState S))) :
    Runs (PersistentLocalState.getLocalState me h : Traceful S) tr st tr := by
  simp only [DY.PersistentLocalState.getLocalState_eq_1, DY.PersistentGlobalState.getGlobalState_eq_1]
  exact Runs.bind (Runs.bind (Runs.getEntry hst) (Runs.pure _ _))
    (Runs.bind (Runs.guard _ rfl) (Runs.pure _ _))

private theorem runs_storeLocal {S : Type} [ExecTraceTypes.Has (PersistentLocalState.State.ExecEntryT S)]
    (tr : ExecTrace) (me : Participant) (st : S) :
    Runs (PersistentLocalState.storeLocalState me st) tr tr.length
      (tr.append (PersistentGlobalState.State.ExecEntryT.mk
        ({ participant := me, state := st } : PersistentLocalState.LocalState S))) := by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1]
  exact Runs.bind (Runs.pure _ _) (Runs.appendEntry _ _)

theorem Runs.getLocalState {tr : ExecTrace} {me : Participant} {h : Nat} {st : TRState}
    (hst : tr.at? h = some (StT me st)) :
    Runs (PersistentLocalState.getLocalState me h : Traceful TRState) tr st tr :=
  runs_getLocal hst

theorem Runs.storeLocalState (tr : ExecTrace) (me : Participant) (st : TRState) :
    Runs (PersistentLocalState.storeLocalState me st) tr tr.length (tr.append (StT me st)) :=
  runs_storeLocal tr me st

theorem Runs.getKey {tr : ExecTrace} {me : Participant} {h : Nat} {kind : KeyKind} {sk : Bytes}
    (hst : tr.at? h = some (StP me { kind, sk })) : Runs (PQXDH.getKey me h kind) tr sk tr :=
  Runs.bind (runs_getLocal hst) (Runs.bind (Runs.guard _ rfl) (Runs.pure _ _))

theorem Runs.lookupIdentity {tr : ExecTrace} {p : Participant} {i : Nat} {ikPk vkPk : Bytes}
    {honest : Bool} (h : tr.at? i = some (EvP (.IdentityRegistered p ikPk vkPk honest))) :
    Runs (PQXDH.lookupIdentity p i) tr (ikPk, vkPk) tr :=
  Runs.bind (Runs.getEntry h) (Runs.bind (Runs.guard _ rfl) (Runs.pure _ _))

/-! ## Triple Ratchet steps -/

theorem Runs.receiveSignalMsg {tr : ExecTrace} {msgH : Nat} {t : Bytes} {msg : TRSignalMsg}
    (hmsg : tr.at? msgH = some (NetE t))
    (hparse : parseTrSignalMsg t = some msg) (hver : msg.version = messageVersion) :
    Runs (TripleRatchet.receiveSignalMsg msgH) tr msg tr := by
  unfold TripleRatchet.receiveSignalMsg
  refine Runs.bind (Runs.receiveMessage hmsg) ?_
  rw [hparse]; exact Runs.bind (Runs.guard _ hver) (Runs.pure _ _)

theorem Runs.verifyMacAndDecrypt {tr : ExecTrace} {st : TRState} {msg : TRSignalMsg}
    {pq seed m : Bytes}
    (hmac : msg.mac = computeMac (trMsgKeys pq seed).macKey st.peerIk st.myIk msg.wire)
    (hdec : SymEnc.symDec (trMsgKeys pq seed).cipherKey (trMsgKeys pq seed).iv msg.ciphertext = some m) :
    Runs (TripleRatchet.verifyMacAndDecrypt st msg pq seed) tr m tr := by
  unfold TripleRatchet.verifyMacAndDecrypt
  refine Runs.bind (Runs.guard _ hmac) ?_
  unfold Runs; rw [hdec]; dsimp only [liftM, monadLift, MonadLift.monadLift]
  rw [Traceful.run_mk]; exact ⟨rfl, rfl⟩

theorem Runs.logSkippedKeys (s : SessionInfo) (pk : Bytes) (r sourceStateIdx : Nat) :
    ∀ (ck : Bytes) (n : UInt32) (k : Nat) (tr : ExecTrace),
      Runs (TripleRatchet.logSkippedKeys s pk r sourceStateIdx ck n k) tr ()
        ((TripleRatchet.logSkippedKeys s pk r sourceStateIdx ck n k).run tr).2.val
  | _, _, 0, _ => by unfold TripleRatchet.logSkippedKeys Runs; rw [Traceful.run_pure]; exact ⟨rfl, rfl⟩
  | ck, n, k + 1, tr => by
    unfold TripleRatchet.logSkippedKeys
    have h2 := Runs.logSkippedKeys s pk r sourceStateIdx (kdfCk ck).1 (n + 1) k
      (tr.append (EvT (TREvent.SkippedKeyStored s pk n (kdfCk ck).2 r sourceStateIdx)))
    have := Runs.bind (f := fun _ =>
        TripleRatchet.logSkippedKeys s pk r sourceStateIdx (kdfCk ck).1 (n + 1) k)
      (Runs.logEvent tr (TREvent.SkippedKeyStored s pk n (kdfCk ck).2 r sourceStateIdx)) h2
    exact ⟨this.1, rfl⟩

/-- The state and new receiver chain of `dhRatchetStep st pk` with fresh secret `dhs`. -/
@[expose] def ratchetState (st : TRState) (pk dhs : Bytes) : TRState × RecvChain :=
  let (rk1, ckr) := createChain st.rk pk st.dhs
  let (rk2, cks) := createChain rk1 pk dhs
  let c : RecvChain := { ratchetKey := pk, chainKey := ckr, index := 0, rIdx := st.rIdx + 2 }
  let recv := (st.recv ++ [c]).drop ((st.recv.length + 1) - maxReceiverChains)
  let pn := if st.ns = 0 then 0 else st.ns - 1
  ({ st with rk := rk2, dhs, cks, ns := 0, pn, rIdx := st.rIdx + 2, recv }, c)

theorem Runs.ensureReceiverChain_ratchet {tr : ExecTrace} {st : TRState} {pk : Bytes}
    (hfind : findRecvChain st.recv pk = none) (hlow : x25519LowOrder pk = false) :
    Runs (TripleRatchet.ensureReceiverChain st pk) tr
      ((ratchetState st pk (rnd tr.length 32)).1, (ratchetState st pk (rnd tr.length 32)).2, true)
      (tr.append (RndE 32)) := by
  rw [TripleRatchet.ensureReceiverChain_eq_recvChainFor]; unfold recvChainFor
  rw [TripleRatchet.dhRatchetStep_eq_guard, hfind, hlow]; dsimp only [ite_false]
  exact Runs.bind (Runs.bind (Runs.guard _ (by simp))
    (Runs.bind (Runs.genRand _ _) (Runs.pure _ _))) (Runs.pure _ _)

theorem Runs.logMessageKeyAndStore (tr : ExecTrace) (me : Participant) (s : SessionInfo)
    (dir : KeyDir) (mk pq : Bytes) (n : UInt32) (rIdx parentStateIdx : Nat) (st : TRState) :
    Runs (TripleRatchet.logMessageKeyAndStore me s dir mk pq n rIdx parentStateIdx st) tr (tr.length + 1)
      ((tr.append (EvT (.MessageKey s dir mk pq n rIdx parentStateIdx))).append (StT me st)) :=
  Runs.bind (Runs.logEvent _ _) (runs_cast (Runs.storeLocalState _ _ _) (append_len _ _) rfl)

abbrev recvSt (st msg : Bytes) : Bytes := ({st, msg} : Spqr.RecvState.SubF Bytes).pack
abbrev recvKey (st msg : Bytes) : Bytes := ({st, msg} : Spqr.RecvKey.SubF Bytes).pack

theorem notInit_send (st coins : Bytes) : (Spqr.spqrSend st coins).1.view? Spqr.InitState.SubF = none :=
  DY.BytesView.view?_pack_eq_none Spqr.InitState.SubF _

theorem notInit_recv (st msg : Bytes) : (recvSt st msg).view? Spqr.InitState.SubF = none :=
  DY.BytesView.view?_pack_eq_none Spqr.InitState.SubF _

abbrev skipTr (tr : ExecTrace) (s : SessionInfo) (pk : Bytes) (c : RecvChain)
    (sourceStateIdx : Nat) (n : UInt32) : ExecTrace :=
  ((TripleRatchet.logSkippedKeys s pk c.rIdx sourceStateIdx c.chainKey c.index
    (n.toNat - c.index.toNat)).run tr).2.val

section DecryptRuns

variable {tr : ExecTrace} {me : Participant} {stH msgH pqH : Nat} {idx : UInt32}
  {st : TRState} {t : Bytes} {msg : TRSignalMsg} {c c' : RecvChain}
  {pq seed m spqr' key : Bytes}

private theorem runs_decrypt_tail {tr0 : ExecTrace} {st1 : TRState} {ratcheted : Bool}
    (hpq : (tr0.append (NetE key)).at? pqH = some (NetE pq))
    (hmac : msg.mac = computeMac (trMsgKeys pq seed).macKey st1.peerIk st1.myIk msg.wire)
    (hdec : SymEnc.symDec (trMsgKeys pq seed).cipherKey (trMsgKeys pq seed).iv msg.ciphertext = some m) :
    let tr1 := if ratcheted then
      ((tr0.append (NetE key)).append (EvT (.DHRatchet me st1.peer msg.ratchetKey (dhPk st1.dhs)))).append
        (EvT (.HonestDH (st1.sessionInfo me) st1.dhs (st1.rIdx - 2)))
      else tr0.append (NetE key)
    let trS := skipTr tr1 (st1.sessionInfo me) msg.ratchetKey c stH msg.counter
    Runs (do
      let _ ← Network.sendMessage key
      let pqSalt ← Network.receiveMessage pqH
      let m ← TripleRatchet.verifyMacAndDecrypt st1 msg pqSalt seed
      if ratcheted then
        ProtocolEvent.logEvent (TREvent.DHRatchet me st1.peer msg.ratchetKey (dhPk st1.dhs))
        ProtocolEvent.logEvent (TREvent.HonestDH (st1.sessionInfo me) st1.dhs (st1.rIdx - 2))
      TripleRatchet.logSkippedKeys (st1.sessionInfo me) msg.ratchetKey c.rIdx stH c.chainKey c.index
        (msg.counter.toNat - c.index.toNat)
      ProtocolEvent.logEvent (TREvent.Received me st1.peer msg.ratchetKey msg.counter m)
      TripleRatchet.logMessageKeyAndStore me (st1.sessionInfo me) .receiver seed pqSalt msg.counter
        c.rIdx stH { st1 with recv := setRecvChain st1.recv c', spqr := spqr' }) tr0 (trS.length + 2)
      (((trS.append (EvT (.Received me st1.peer msg.ratchetKey msg.counter m))).append
        (EvT (.MessageKey (st1.sessionInfo me) .receiver seed pq msg.counter c.rIdx stH))).append
        (StT me { st1 with recv := setRecvChain st1.recv c', spqr := spqr' })) := by
  refine Runs.bind (Runs.sendMessage _ _) (Runs.bind (Runs.receiveMessage hpq)
    (Runs.bind (Runs.verifyMacAndDecrypt hmac hdec) ?_))
  cases ratcheted
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Runs.bind (Runs.logSkippedKeys _ _ _ _ _ _ _ _) (Runs.bind (Runs.logEvent _ _)
      (runs_cast (Runs.logMessageKeyAndStore _ _ _ _ _ _ _ _ _ _) (by rw [append_len, Nat.add_assoc]) rfl))
  · simp only [↓reduceIte]
    exact Runs.bind (Runs.logEvent _ _) (Runs.bind (Runs.logEvent _ _)
      (Runs.bind (Runs.logSkippedKeys _ _ _ _ _ _ _ _) (Runs.bind (Runs.logEvent _ _)
        (runs_cast (Runs.logMessageKeyAndStore _ _ _ _ _ _ _ _ _ _) (by rw [append_len, Nat.add_assoc]) rfl))))

theorem Runs.messageDecrypt_noRatchet (hst : tr.at? stH = some (StT me st))
    (hmsg : tr.at? msgH = some (NetE t)) (hparse : parseTrSignalMsg t = some msg)
    (hver : msg.version = messageVersion) (hfind : findRecvChain st.recv msg.ratchetKey = some c)
    (hcons : consumeMessageKey c msg.counter = some (seed, c'))
    (hrecv : Spqr.spqrRecv st.spqr msg.pqRatchet idx = some (spqr', key))
    (hpq : (tr.append (NetE key)).at? pqH = some (NetE pq))
    (hmac : msg.mac = computeMac (trMsgKeys pq seed).macKey st.peerIk st.myIk msg.wire)
    (hdec : SymEnc.symDec (trMsgKeys pq seed).cipherKey (trMsgKeys pq seed).iv msg.ciphertext = some m)
    {stOut : TRState} (hout : { st with recv := setRecvChain st.recv c', spqr := spqr' } = stOut) :
    let trS := skipTr (tr.append (NetE key)) (st.sessionInfo me) msg.ratchetKey c stH msg.counter
    Runs (TripleRatchet.messageDecrypt me stH msgH pqH idx) tr (trS.length + 2)
      (((trS.append (EvT (.Received me st.peer msg.ratchetKey msg.counter m))).append
        (EvT (.MessageKey (st.sessionInfo me) .receiver seed pq msg.counter c.rIdx stH))).append
        (StT me stOut)) := by
  subst hout; rw [TripleRatchet.messageDecrypt_eq_inline]
  have hf : Runs (TripleRatchet.ensureReceiverChain st msg.ratchetKey) tr (st, c, false) tr := by
    rw [TripleRatchet.ensureReceiverChain_eq_recvChainFor]; unfold recvChainFor; rw [hfind]; exact Runs.pure _ _
  refine Runs.bind (Runs.getLocalState hst) (Runs.bind (Runs.receiveSignalMsg hmsg hparse hver)
    (Runs.bind hf ?_)); dsimp only; rw [hcons]; dsimp only; rw [hrecv]; dsimp only
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    runs_decrypt_tail (me := me) (stH := stH) (ratcheted := false) hpq hmac hdec

theorem Runs.messageDecrypt_ratchet {st' : TRState} (hst : tr.at? stH = some (StT me st))
    (hmsg : tr.at? msgH = some (NetE t)) (hparse : parseTrSignalMsg t = some msg)
    (hver : msg.version = messageVersion) (hfind : findRecvChain st.recv msg.ratchetKey = none)
    (hlow : x25519LowOrder msg.ratchetKey = false)
    (hrs : ratchetState st msg.ratchetKey (rnd tr.length 32) = (st', c))
    (hcons : consumeMessageKey c msg.counter = some (seed, c'))
    (hrecv : Spqr.spqrRecv st'.spqr msg.pqRatchet idx = some (spqr', key))
    (hpq : ((tr.append (RndE 32)).append (NetE key)).at? pqH = some (NetE pq))
    (hmac : msg.mac = computeMac (trMsgKeys pq seed).macKey st'.peerIk st'.myIk msg.wire)
    (hdec : SymEnc.symDec (trMsgKeys pq seed).cipherKey (trMsgKeys pq seed).iv msg.ciphertext = some m)
    {stOut : TRState} (hout : { st' with recv := setRecvChain st'.recv c', spqr := spqr' } = stOut) :
    let tr1 := (((tr.append (RndE 32)).append (NetE key)).append
        (EvT (.DHRatchet me st'.peer msg.ratchetKey (dhPk st'.dhs)))).append
        (EvT (.HonestDH (st'.sessionInfo me) st'.dhs (st'.rIdx - 2)))
    let trS := skipTr tr1 (st'.sessionInfo me) msg.ratchetKey c stH msg.counter
    Runs (TripleRatchet.messageDecrypt me stH msgH pqH idx) tr (trS.length + 2)
      (((trS.append (EvT (.Received me st'.peer msg.ratchetKey msg.counter m))).append
        (EvT (.MessageKey (st'.sessionInfo me) .receiver seed pq msg.counter c.rIdx stH))).append
        (StT me stOut)) := by
  subst hout; rw [TripleRatchet.messageDecrypt_eq_inline]
  have he := Runs.ensureReceiverChain_ratchet (tr := tr) hfind hlow; rw [hrs] at he
  refine Runs.bind (Runs.getLocalState hst) (Runs.bind (Runs.receiveSignalMsg hmsg hparse hver)
    (Runs.bind he ?_)); dsimp only; rw [hcons]; dsimp only; rw [hrecv]; dsimp only
  simpa only [↓reduceIte] using
    runs_decrypt_tail (me := me) (stH := stH) (ratcheted := true) hpq hmac hdec

theorem Runs.messageDecryptSkipped {skH rIdx srcIdx : Nat} {s : SessionInfo} {pk : Bytes} {n : UInt32}
    (hst : tr.at? stH = some (StT me st)) (hmsg : tr.at? msgH = some (NetE t))
    (hparse : parseTrSignalMsg t = some msg) (hver : msg.version = messageVersion)
    (hsk : tr.at? skH = some (EvT (.SkippedKeyStored s pk n seed rIdx srcIdx)))
    (heq : s = st.sessionInfo me ∧ pk = msg.ratchetKey ∧ n = msg.counter ∧
      (TripleRatchet.findRecvChain st.recv pk).isSome = true)
    (hunused : (!TripleRatchet.skippedKeyUsedB tr skH) = true)
    (hrecv : Spqr.spqrRecv st.spqr msg.pqRatchet idx = some (spqr', key))
    (hpq : (tr.append (NetE key)).at? pqH = some (NetE pq))
    (hmac : msg.mac = computeMac (trMsgKeys pq seed).macKey st.peerIk st.myIk msg.wire)
    (hdec : SymEnc.symDec (trMsgKeys pq seed).cipherKey (trMsgKeys pq seed).iv msg.ciphertext = some m)
    {stOut : TRState} (hout : { st with spqr := spqr' } = stOut) :
    let tr0 := ((tr.append (NetE key)).append (EvT (.SkippedKeyUsed s skH))).append
      (EvT (.Received me st.peer pk n m))
    Runs (TripleRatchet.messageDecryptSkipped me stH msgH skH pqH idx) tr (tr0.length + 1)
      ((tr0.append (EvT (.MessageKey s .receiver seed pq n rIdx stH))).append (StT me stOut)) := by
  subst hout; unfold TripleRatchet.messageDecryptSkipped
  refine Runs.bind (Runs.getLocalState hst) (Runs.bind (Runs.receiveSignalMsg hmsg hparse hver)
    (Runs.bind (Runs.getEntry hsk) (Runs.bind (Runs.guard _ heq)
    (Runs.bind (Runs.guardTrace hunused) ?_))))
  rw [hrecv]; dsimp only
  exact Runs.bind (Runs.sendMessage _ _) (Runs.bind (Runs.receiveMessage hpq)
    (Runs.bind (Runs.verifyMacAndDecrypt hmac hdec) (Runs.bind (Runs.logEvent _ _)
    (Runs.bind (Runs.logEvent _ _) (Runs.logMessageKeyAndStore _ _ _ _ _ _ _ _ _ _)))))

end DecryptRuns

@[expose] def encMsg (st : TRState) (coins pq m : Bytes) : Bytes :=
  let keys := trMsgKeys pq (kdfCk st.cks).2
  let wire := trHonestWireMsg (dhPk st.dhs) st.ns st.pn
    (SymEnc.symEnc keys.cipherKey keys.iv m) (Spqr.spqrSend st.spqr coins).2.2
  Concat.concat wire (computeMac keys.macKey st.myIk st.peerIk wire)

@[expose] def encSt (st : TRState) (coins : Bytes) : TRState :=
  { st with cks := (kdfCk st.cks).1, ns := st.ns + 1, spqr := (Spqr.spqrSend st.spqr coins).1 }

@[expose] def encTr (tr : ExecTrace) (me : Participant) (stH : Nat) (st : TRState) (pq : Bytes) :
    ExecTrace :=
  let m := rnd tr.length 32
  let coins := rnd (tr.length + 1) 32
  ((((((tr.append (RndE 32)).append (RndE 32)).append (NetE (Spqr.spqrSend st.spqr coins).2.1)).append
    (EvT (.Sent me st.peer (dhPk st.dhs) st.ns m))).append
    (EvT (.MessageKey (st.sessionInfo me) .sender (kdfCk st.cks).2 pq st.ns st.rIdx stH))).append
    (StT me (encSt st coins))).append
    (NetE (encMsg st coins pq m))

theorem Runs.messageEncrypt {tr : ExecTrace} {me : Participant} {stH pqH : Nat} {st : TRState}
    {pq : Bytes} (hst : tr.at? stH = some (StT me st)) (hns : st.ns ≠ u32Max)
    (hpq : (((tr.append (RndE 32)).append (RndE 32)).append
      (NetE (Spqr.spqrSend st.spqr (rnd (tr.length + 1) 32)).2.1)).at? pqH = some (NetE pq)) :
    Runs (TripleRatchet.messageEncrypt me stH 32 pqH) tr (tr.length + 6) (encTr tr me stH st pq) := by
  unfold TripleRatchet.messageEncrypt
  have hpq' : (((tr.append (RndE 32)).append (RndE 32)).append (NetE (Spqr.spqrSend st.spqr
      (rnd (tr.append (RndE 32)).length 32)).2.1)).at? pqH = some (NetE pq) := by
    rw [append_len]; exact hpq
  refine Runs.bind (Runs.getLocalState hst) (Runs.bind (Runs.guard _ hns)
    (Runs.bind (Runs.genRand _ _) (Runs.bind (Runs.genRand _ _) (Runs.bind (Runs.sendMessage _ _)
    (Runs.bind (Runs.receiveMessage hpq') (Runs.bind (Runs.logEvent _ _)
    (Runs.bind (Runs.logMessageKeyAndStore _ _ _ _ _ _ _ _ _ _) ?_)))))))
  refine runs_cast (Runs.sendMessage _ _)
    (by simp only [NetE, EvT, StT, append_len, Nat.add_assoc])
    (by simp only [encTr, encSt, encMsg, RndE, NetE, EvT, StT, append_len]; rfl)

/-! ## Session-State and Skipped-Key Exposure Transitions -/

private theorem runs_log_send {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    (tr : ExecTrace) (ev : Ev) (b : Bytes) :
    Runs (do ProtocolEvent.logEvent ev; Network.sendMessage b) tr (tr.length + 1)
      ((tr.append (ProtocolEvent.ExecEntryT.mk ev)).append (NetE b)) :=
  Runs.bind (Runs.logEvent _ _) (runs_cast (Runs.sendMessage _ _) (append_len _ _) rfl)

@[expose] def exposeRkTr (tr : ExecTrace) (me : Participant) (st : TRState) : ExecTrace :=
  (tr.append (EvT (.ExposedRK (st.sessionInfo me) st.rk st.rIdx))).append (NetE st.rk)
@[expose] def exposeDhsTr (tr : ExecTrace) (me : Participant) (st : TRState) : ExecTrace :=
  (tr.append (EvT (.ExposedDHs (st.sessionInfo me) st.dhs st.rIdx))).append (NetE st.dhs)
@[expose] def exposeCksTr (tr : ExecTrace) (me : Participant) (st : TRState) : ExecTrace :=
  (tr.append (EvT (.ExposedCKs (st.sessionInfo me) st.cks st.ns st.rIdx))).append (NetE st.cks)
@[expose] def exposeCkrTr (tr : ExecTrace) (me : Participant) (st : TRState) (c : RecvChain) : ExecTrace :=
  (tr.append (EvT (.ExposedCKr (st.sessionInfo me) c.chainKey c.index c.rIdx))).append (NetE c.chainKey)
@[expose] def exposeSpqrTr (tr : ExecTrace) (me : Participant) (st : TRState) : ExecTrace :=
  (tr.append (EvT (.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx))).append (NetE st.spqr)
@[expose] def exposeSkippedTr (tr : ExecTrace) (s : SessionInfo) (seed : Bytes) (n : UInt32) (rIdx : Nat) :
    ExecTrace :=
  (tr.append (EvT (.ExposedMK s seed n rIdx))).append (NetE seed)

section ExposeRuns
variable {tr : ExecTrace} {me : Participant} {stH : Nat} {st : TRState}

theorem Runs.exposeRk (hst : tr.at? stH = some (StT me st)) :
    Runs (TripleRatchet.exposeKey me stH .rk) tr (tr.length + 1) (exposeRkTr tr me st) :=
  Runs.bind (Runs.getLocalState hst) (runs_log_send _ _ _)

theorem Runs.exposeDhs (hst : tr.at? stH = some (StT me st)) :
    Runs (TripleRatchet.exposeKey me stH .dhs) tr (tr.length + 1) (exposeDhsTr tr me st) :=
  Runs.bind (Runs.getLocalState hst) (runs_log_send _ _ _)

theorem Runs.exposeCks (hst : tr.at? stH = some (StT me st)) :
    Runs (TripleRatchet.exposeKey me stH .cks) tr (tr.length + 1) (exposeCksTr tr me st) :=
  Runs.bind (Runs.getLocalState hst) (runs_log_send _ _ _)

theorem Runs.exposeCkr {pk : Bytes} {c : RecvChain} (hst : tr.at? stH = some (StT me st))
    (hfind : findRecvChain st.recv pk = some c) :
    Runs (TripleRatchet.exposeKey me stH (.ckr pk)) tr (tr.length + 1) (exposeCkrTr tr me st c) := by
  unfold TripleRatchet.exposeKey
  refine Runs.bind (Runs.getLocalState hst) ?_; dsimp only; rw [hfind]; exact runs_log_send _ _ _

theorem Runs.exposeSpqr (hst : tr.at? stH = some (StT me st)) :
    Runs (TripleRatchet.exposeSpqr me stH) tr (tr.length + 1) (exposeSpqrTr tr me st) :=
  Runs.bind (Runs.getLocalState hst) (runs_log_send _ _ _)

theorem Runs.exposeSkipped {skH : Nat} {s : SessionInfo} {pk : Bytes} {n : UInt32} {seed : Bytes}
    {rIdx srcIdx : Nat} (hsk : tr.at? skH = some (EvT (.SkippedKeyStored s pk n seed rIdx srcIdx)))
    (hunused : (!TripleRatchet.receiverKeyUsedB tr s seed n rIdx) = true) :
    Runs (TripleRatchet.exposeSkipped skH) tr (tr.length + 1) (exposeSkippedTr tr s seed n rIdx) :=
  Runs.bind (Runs.getEntry hsk) (Runs.bind (Runs.guardTrace hunused) (runs_log_send _ _ _))

end ExposeRuns

/-! ## Equational theory, wire-format, and key-schedule agreement helpers -/

theorem length_hmac (k m : Bytes) : (hmac k m).length = 32 := by
  simp only [hmac, KdfExtract.kdfExtract]
  simp [Bytes.length.eq, DY.KdfExtract.KdfExtract.SubF.length_eq_1]

theorem parse_honest (rk ct pqm mk ikS ikR : Bytes) (n pn : UInt32) :
    parseTrSignalMsg (Concat.concat (trHonestWireMsg rk n pn ct pqm)
      (computeMac mk ikS ikR (trHonestWireMsg rk n pn ct pqm))) =
    some { wire := trHonestWireMsg rk n pn ct pqm,
           mac := computeMac mk ikS ikR (trHonestWireMsg rk n pn ct pqm),
           version := 4, ratchetKey := rk, counter := n, ciphertext := ct, pqRatchet := pqm } := by
  have hl : (Concat.concat (trHonestWireMsg rk n pn ct pqm)
      (computeMac mk ikS ikR (trHonestWireMsg rk n pn ct pqm))).length - Trunc.trunc8Length =
      (trHonestWireMsg rk n pn ct pqm).length := by
    simp [computeMac, Trunc.length_trunc8, length_hmac, Trunc.trunc8Length]
  simp only [parseTrSignalMsg, hl, Concat.split_concat]
  simp only [trHonestWireMsg, bind, Option.bind, TrWire.trWireMsgFields?_trWireMsg]; rfl

@[expose] def encSig (st : TRState) (coins pq m : Bytes) : TRSignalMsg :=
  let keys := trMsgKeys pq (kdfCk st.cks).2
  let wire := trHonestWireMsg (dhPk st.dhs) st.ns st.pn
    (SymEnc.symEnc keys.cipherKey keys.iv m) (Spqr.spqrSend st.spqr coins).2.2
  { wire, mac := computeMac keys.macKey st.myIk st.peerIk wire, version := 4,
    ratchetKey := dhPk st.dhs, counter := st.ns,
    ciphertext := SymEnc.symEnc keys.cipherKey keys.iv m,
    pqRatchet := (Spqr.spqrSend st.spqr coins).2.2 }

theorem parse_encMsg (st : TRState) (coins pq m : Bytes) :
    parseTrSignalMsg (encMsg st coins pq m) = some (encSig st coins pq m) :=
  parse_honest _ _ _ _ _ _ _ _

theorem mac_ok {stS stR : TRState} {coins pq m seed : Bytes} (hseed : (kdfCk stS.cks).2 = seed)
    (h1 : stR.peerIk = stS.myIk) (h2 : stR.myIk = stS.peerIk) :
    (encSig stS coins pq m).mac = computeMac (trMsgKeys pq seed).macKey stR.peerIk stR.myIk
        (encSig stS coins pq m).wire := by
  subst hseed; rw [h1, h2]; rfl

theorem dec_ok {stS : TRState} {coins pq m seed : Bytes} (hseed : (kdfCk stS.cks).2 = seed) :
    SymEnc.symDec (trMsgKeys pq seed).cipherKey (trMsgKeys pq seed).iv
      (encSig stS coins pq m).ciphertext = some m := by
  subst hseed; exact SymEnc.symDec_symEnc _ _ _

private theorem norm_dhPk_loc (a : Bytes) : X25519.normalizeX25519Key (dhPk a) = dhPk a := by
  dsimp only [X25519.normalizeX25519Key, DiffieHellman.dhPk, DiffieHellman.instCanDHBytes]
  rw [DY.BytesView.view?_pack_eq_none X25519.Variant.SubF]

theorem createChain_comm (rk a b : Bytes) : createChain rk (dhPk a) b = createChain rk (dhPk b) a := by
  simp only [createChain, DY.X25519.agree, norm_dhPk_loc, DiffieHellman.dh_commutes]

theorem rnd_inj {t t' n n' : Nat} (h : rnd t n = rnd t' n') : t = t' := by
  have := congrArg (fun b => Bytes.view? b Random.Random) h
  simp only [rnd, BytesView.view_pack, Option.some.injEq, Random.Random.mk.injEq] at this
  exact this.1

theorem dhPk_inj {a b : Bytes} (h : dhPk a = dhPk b) : a = b := by
  have := congrArg (fun x => Bytes.view? x DiffieHellman.DhPk.SubF) h
  simpa only [dhPk, BytesView.view_pack, Option.some.injEq, DiffieHellman.DhPk.SubF.mk.injEq] using this

theorem dhPk_rnd_ne {t t' : Nat} (h : t ≠ t') : dhPk (rnd t 32) ≠ dhPk (rnd t' 32) :=
  fun e => h (rnd_inj (dhPk_inj e))

theorem kemDecap_kemEncap (sk e : Bytes) :
    kemDecap sk (kemEncap (kemPk sk) e).1 = some (kemEncap (kemPk sk) e).2 := by
  simp only [kemDecap, kemEncap, kemPk, BytesView.view_pack, ↓reduceIte]

theorem agree_comm (a b : Bytes) : agree (dhPk a) b = agree (dhPk b) a := by
  simp only [agree, norm_dhPk_loc, DiffieHellman.dh_commutes]

private theorem bobAgreement_honest_opt (ikA ek ikB spk pqsk e : Bytes) (opk : Option Bytes) :
    bobAgreement ikB spk pqsk opk (dhPk ikA) (dhPk ek)
      (aliceAgreement ikA ek (dhPk ikB) (dhPk spk) (kemPk pqsk) (opk.map dhPk) e).1 =
    some (aliceAgreement ikA ek (dhPk ikB) (dhPk spk) (kemPk pqsk) (opk.map dhPk) e).2 := by
  simp only [aliceAgreement, bobAgreement, errToOption, kemDecap_kemEncap, Option.getD_some]
  rw [agree_comm ikA spk, agree_comm ek ikB, agree_comm ek spk]
  cases opk with
  | none => rfl
  | some o =>
    show some (pqxdhKdf (pqxdhIkm _ _ _ (some (agree (dhPk ek) o)) _)) =
      some (pqxdhKdf (pqxdhIkm _ _ _ (some (agree (dhPk o) ek)) _))
    rw [agree_comm ek o]

theorem bobAgreement_honest (ikA ek ikB spk pqsk e : Bytes) :
    bobAgreement ikB spk pqsk none (dhPk ikA) (dhPk ek)
      (aliceAgreement ikA ek (dhPk ikB) (dhPk spk) (kemPk pqsk) none e).1 =
    some (aliceAgreement ikA ek (dhPk ikB) (dhPk spk) (kemPk pqsk) none e).2 :=
  bobAgreement_honest_opt ikA ek ikB spk pqsk e none

theorem bobAgreement_honest_opk (ikA ek ikB spk pqsk opk e : Bytes) :
    bobAgreement ikB spk pqsk (some opk) (dhPk ikA) (dhPk ek)
      (aliceAgreement ikA ek (dhPk ikB) (dhPk spk) (kemPk pqsk) (some (dhPk opk)) e).1 =
    some (aliceAgreement ikA ek (dhPk ikB) (dhPk spk) (kemPk pqsk) (some (dhPk opk)) e).2 :=
  bobAgreement_honest_opt ikA ek ikB spk pqsk e (some opk)

/-! ## Session Starts (`aliceStart`, `bobStart`), with and without OPK -/

abbrev aliceOutOpt (tr : ExecTrace) (ikA ikBPk spkPk pqPk : Bytes) (opkPk : Option Bytes) :
    AliceHandshakeOut := ComposedRuns.aliceOutOpt tr ikA ikBPk spkPk pqPk opkPk
abbrev aliceOut (tr : ExecTrace) (ikA ikBPk spkPk pqPk : Bytes) : AliceHandshakeOut :=
  ComposedRuns.aliceOut tr ikA ikBPk spkPk pqPk
abbrev aliceOutOpk (tr : ExecTrace) (ikA ikBPk spkPk pqPk opkPk : Bytes) : AliceHandshakeOut :=
  ComposedRuns.aliceOutOpt tr ikA ikBPk spkPk pqPk (some opkPk)

@[expose] def aliceSt (b : Participant) (o : AliceHandshakeOut) (dhsA : Bytes) : TRState :=
  { peer := b, myIk := serializedIk o.ikA, peerIk := serializedIk o.ikB,
    rk := (createChain o.keys.rk o.spk dhsA).1, dhs := dhsA,
    cks := (createChain o.keys.rk o.spk dhsA).2, ns := 0, pn := 0,
    sid := Concat.concat (dhPk dhsA) o.keys.rk, initiator := true, rIdx := 1,
    recv := [{ ratchetKey := o.spk, chainKey := o.keys.ck, index := 0, rIdx := 1 }],
    spqr := Spqr.spqrInit o.keys.pqr spqrA2B }

@[expose] def aliceTrOpt (tr : ExecTrace) (a b : Participant) (ikA ikBPk spkPk pqPk : Bytes)
    (opkPk : Option Bytes) : ExecTrace :=
  let o := aliceOutOpt tr ikA ikBPk spkPk pqPk opkPk
  let dhsA := rnd (tr.length + 2) 32
  ((((((((tr.append (RndE 32)).append (RndE 32)).append (RndE 32)).append (NetE o.ek)).append (NetE o.ct)).append
    (EvP (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys))).append
    (EvT (.InitSession a b (dhPk dhsA) o.spk))).append
    (EvC (.HandshakeSession ((aliceSt b o dhsA).sessionInfo a) (tr.length + 5)))).append
    (StT a (aliceSt b o dhsA))

abbrev aliceTr (tr : ExecTrace) (a b : Participant) (ikA ikBPk spkPk pqPk : Bytes) : ExecTrace :=
  aliceTrOpt tr a b ikA ikBPk spkPk pqPk none
abbrev aliceTrOpk (tr : ExecTrace) (a b : Participant) (ikA ikBPk spkPk pqPk opkPk : Bytes) :
    ExecTrace := aliceTrOpt tr a b ikA ikBPk spkPk pqPk (some opkPk)

section AliceStart

variable {tr : ExecTrace} {a b : Participant} {idH regB : Nat} {h : BundleHandles}
  {ikA ikBPk vkB spkPk spkSig pqPk pqSig : Bytes} {honest : Bool}

private theorem Runs.aliceStart_of_hs {opkPk : Option Bytes}
    (hhs : Runs (PQXDH.aliceHandshake a b idH regB h) tr (aliceOutOpt tr ikA ikBPk spkPk pqPk opkPk)
      ((tr.append (RndE 32)).append (RndE 32))) :
    Runs (Composed.aliceStart a b idH regB h) tr (tr.length + 8) (aliceTrOpt tr a b ikA ikBPk spkPk pqPk opkPk) := by
  rw [Composed.aliceStart_eq_inline]
  refine Runs.bind hhs (Runs.bind (Runs.genRand _ _) (Runs.bind (Runs.sendMessage _ _)
    (Runs.bind (Runs.sendMessage _ _) (Runs.bind (Runs.traceLength _)
    (Runs.bind (Runs.logEvent _ _) (Runs.bind (Runs.logEvent _ _) (Runs.bind (Runs.logEvent _ _) ?_)))))))
  refine runs_cast (Runs.storeLocalState _ _ _)
    (by simp only [RndE, NetE, append_len, Nat.add_assoc])
    (by simp only [aliceTrOpt, aliceSt, createChain, RndE, NetE, EvP, EvT, EvC, StT, append_len, Nat.add_assoc]; rfl)

variable (hid : tr.at? idH = some (StP a { kind := .identity, sk := ikA }))
  (hreg : tr.at? regB = some (EvP (.IdentityRegistered b ikBPk vkB honest)))
  (hspk : tr.at? h.spk = some (NetE spkPk)) (hspkSig : tr.at? h.spkSig = some (NetE spkSig))
  (hpq : tr.at? h.pqpk = some (NetE pqPk)) (hpqSig : tr.at? h.pqpkSig = some (NetE pqSig))
  (hv1 : Signature.verify vkB (encodeEC spkPk) spkSig = true)
  (hv2 : Signature.verify vkB (encodeKEM pqPk) pqSig = true)
include hid hreg hspk hspkSig hpq hpqSig hv1 hv2

private theorem Runs.aliceHandshakeOpt {opkPk : Option Bytes}
    (hopk : match h.opk, opkPk with | none, none => True | some oi, some pk => tr.at? oi = some (NetE pk) | _, _ => False)
    (hlowSpk : x25519LowOrder spkPk = false) (hlowOpk : (opkPk.all (!x25519LowOrder ·)) = true) :
    Runs (PQXDH.aliceHandshake a b idH regB h) tr (aliceOutOpt tr ikA ikBPk spkPk pqPk opkPk)
      ((tr.append (RndE 32)).append (RndE 32)) := by
  unfold PQXDH.aliceHandshake
  refine Runs.bind (Runs.getKey hid) (Runs.bind (Runs.lookupIdentity hreg)
    (Runs.bind (Runs.receiveMessage hspk) (Runs.bind (Runs.receiveMessage hspkSig)
    (Runs.bind (Runs.receiveMessage hpq) (Runs.bind (Runs.receiveMessage hpqSig)
    (Runs.bind (Runs.guard _ hv1) (Runs.bind (Runs.guard _ hv2) ?_)))))))
  rcases h with ⟨_, _, _, _, _ | i⟩ <;> cases opkPk <;> first
    | exact False.elim hopk
    | (dsimp only; try refine Runs.bind (Runs.receiveMessage hopk) ?_
       refine Runs.bind (Runs.pure _ _) (Runs.bind (Runs.genRand _ _)
         (Runs.bind (Runs.guard _ (show (!x25519LowOrder spkPk) = true by simp [hlowSpk]))
         (Runs.bind (Runs.guard _ hlowOpk) (Runs.bind (Runs.genRand _ _) ?_))))
       simpa only [aliceOutOpt, ComposedRuns.aliceOutOpt, ComposedRuns.rnd, rnd, append_len] using Runs.pure _ _)

theorem Runs.aliceHandshake (hopk : h.opk = none) (hlow : x25519LowOrder spkPk = false) :
    Runs (PQXDH.aliceHandshake a b idH regB h) tr (aliceOut tr ikA ikBPk spkPk pqPk)
      ((tr.append (RndE 32)).append (RndE 32)) :=
  Runs.aliceHandshakeOpt (opkPk := none) hid hreg hspk hspkSig hpq hpqSig hv1 hv2 (by simp [hopk]) hlow rfl

theorem Runs.aliceStart (hopk : h.opk = none) (hlow : x25519LowOrder spkPk = false) :
    Runs (Composed.aliceStart a b idH regB h) tr (tr.length + 8) (aliceTr tr a b ikA ikBPk spkPk pqPk) :=
  Runs.aliceStart_of_hs (Runs.aliceHandshake hid hreg hspk hspkSig hpq hpqSig hv1 hv2 hopk hlow)

theorem Runs.aliceStartOpk {oi : Nat} {opkPk : Bytes} (hopkEq : h.opk = some oi)
    (hopk : tr.at? oi = some (NetE opkPk)) (hlowSpk : x25519LowOrder spkPk = false)
    (hlowOpk : ((some opkPk).all (!x25519LowOrder ·)) = true) :
    Runs (Composed.aliceStart a b idH regB h) tr (tr.length + 8) (aliceTrOpk tr a b ikA ikBPk spkPk pqPk opkPk) :=
  Runs.aliceStart_of_hs (Runs.aliceHandshakeOpt (opkPk := some opkPk) hid hreg hspk hspkSig hpq hpqSig
    hv1 hv2 (by rw [hopkEq]; exact hopk) hlowSpk hlowOpk)

end AliceStart

abbrev bobOutOpt (ikB spk pqsk : Bytes) (opkSk : Option Bytes) (ikAPk ek ct : Bytes)
    (keys : HandshakeKeys) : BobHandshakeOut := ComposedRuns.bobOutOpt ikB spk pqsk opkSk ikAPk ek ct keys
abbrev bobOut (ikB spk pqsk ikAPk ek ct : Bytes) (keys : HandshakeKeys) : BobHandshakeOut :=
  ComposedRuns.bobOut ikB spk pqsk ikAPk ek ct keys
abbrev bobOutOpk (ikB spk pqsk opkSk ikAPk ek ct : Bytes) (keys : HandshakeKeys) :
    BobHandshakeOut := ComposedRuns.bobOutOpt ikB spk pqsk (some opkSk) ikAPk ek ct keys

@[expose] def bobSt0 (a : Participant) (ikB spk ikAPk : Bytes) (keys : HandshakeKeys) (msg : TRSignalMsg) :
    TRState :=
  { peer := a, myIk := serializedIk (dhPk ikB), peerIk := serializedIk ikAPk, rk := keys.rk,
    dhs := spk, cks := keys.ck, ns := 0, pn := 0,
    sid := Concat.concat (X25519.normalizeX25519Key msg.ratchetKey) keys.rk,
    initiator := false, rIdx := 0, recv := [], spqr := Spqr.spqrInit keys.pqr spqrB2A }

section BobStart

variable {tr : ExecTrace} {b a : Participant} {kh : BobKeyHandles} {regA : Nat}
  {mh : PreKeyMsgHandles} {pqH : Nat} {spqrIdx : UInt32}
  {ikB spk pqsk ikAPk vkA ek ct t pq m seed spqr' key : Bytes} {honest : Bool}
  {keys : HandshakeKeys} {msg : TRSignalMsg} {st' : TRState} {c c' : RecvChain}

abbrev bobStartGoal (tr : ExecTrace) (b a : Participant) (kh : BobKeyHandles) (regA : Nat)
    (mh : PreKeyMsgHandles) (pqH : Nat) (spqrIdx : UInt32) (ikB spk pqsk : Bytes) (opkSk : Option Bytes)
    (ikAPk ek ct pq m seed key : Bytes) (keys : HandshakeKeys) (msg : TRSignalMsg)
    (st' stOut : TRState) (c : RecvChain) : Prop :=
  let o := bobOutOpt ikB spk pqsk opkSk ikAPk ek ct keys
  let tr1 := match opkSk with
    | none => (tr.append (RndE 32)).append (NetE key)
    | some sk => ((tr.append (RndE 32)).append (NetE key)).append (EvP (.OPKUsed b (dhPk sk)))
  let tr5 := (((tr1.append (EvP (.BobDone b a o.ikB o.ikA o.spk o.pqpk o.opk o.ek o.ct o.keys))).append
      (EvT (.DHRatchet b st'.peer msg.ratchetKey (dhPk st'.dhs)))).append
      (EvT (.HonestDH (st'.sessionInfo b) st'.dhs (st'.rIdx - 2)))).append
      (EvC (.HandshakeSession (st'.sessionInfo b) tr1.length))
  let child := tr5.length + (msg.counter.toNat - c.index.toNat) + 2
  let trS := skipTr tr5 (st'.sessionInfo b) msg.ratchetKey c child msg.counter
  Runs (Composed.bobStart b a kh regA mh pqH spqrIdx) tr (trS.length + 2)
    (((trS.append (EvT (.Received b st'.peer msg.ratchetKey msg.counter m))).append
      (EvT (.MessageKey (st'.sessionInfo b) .receiver seed pq msg.counter c.rIdx child))).append
      (StT b stOut))

theorem Runs.bobHandshakeOpt {h : BobKeyHandles} {ekH ctH : Nat} {opkSk : Option Bytes}
    (hik : tr.at? h.ik = some (StP b { kind := .identity, sk := ikB }))
    (hspk : tr.at? h.spk = some (StP b { kind := .signedPrekey, sk := spk }))
    (hpq : tr.at? h.pqspk = some (StP b { kind := .pqPrekey, sk := pqsk }))
    (hopk : match h.opk, opkSk with | none, none => True | some oi, some sk => tr.at? oi = some (StP b { kind := .oneTimePrekey, sk }) | _, _ => False)
    (hreg : tr.at? regA = some (EvP (.IdentityRegistered a ikAPk vkA honest)))
    (hek : tr.at? ekH = some (NetE ek)) (hct : tr.at? ctH = some (NetE ct))
    (hcan : isCanonicalKey ek = true) (hagree : bobAgreement ikB spk pqsk opkSk ikAPk ek ct = some keys) :
    Runs (PQXDH.bobHandshake b a h regA ekH ctH) tr (bobOutOpt ikB spk pqsk opkSk ikAPk ek ct keys) tr := by
  unfold PQXDH.bobHandshake
  refine Runs.bind (Runs.getKey hik) (Runs.bind (Runs.getKey hspk) (Runs.bind (Runs.getKey hpq) ?_))
  rcases h with ⟨_, _, _, _ | i⟩ <;> cases opkSk <;> first
    | exact False.elim hopk
    | (dsimp only; try refine Runs.bind (Runs.getKey hopk) ?_
       refine Runs.bind (Runs.pure _ _) (Runs.bind (Runs.lookupIdentity hreg)
         (Runs.bind (Runs.receiveMessage hek) (Runs.bind (Runs.receiveMessage hct)
         (Runs.bind (Runs.guard _ hcan) ?_))))
       rw [hagree]; exact Runs.pure _ _)

theorem Runs.bobHandshake {h : BobKeyHandles} {ekH ctH : Nat}
    (hik : tr.at? h.ik = some (StP b { kind := .identity, sk := ikB }))
    (hspk : tr.at? h.spk = some (StP b { kind := .signedPrekey, sk := spk }))
    (hpq : tr.at? h.pqspk = some (StP b { kind := .pqPrekey, sk := pqsk })) (hopk : h.opk = none)
    (hreg : tr.at? regA = some (EvP (.IdentityRegistered a ikAPk vkA honest)))
    (hek : tr.at? ekH = some (NetE ek)) (hct : tr.at? ctH = some (NetE ct))
    (hcan : isCanonicalKey ek = true) (hagree : bobAgreement ikB spk pqsk none ikAPk ek ct = some keys) :
    Runs (PQXDH.bobHandshake b a h regA ekH ctH) tr (bobOut ikB spk pqsk ikAPk ek ct keys) tr :=
  Runs.bobHandshakeOpt (opkSk := none) hik hspk hpq (by simp [hopk]) hreg hek hct hcan hagree

theorem Runs.bobStart_of_hs {opkSk : Option Bytes}
    (hhs : Runs (PQXDH.bobHandshake b a kh regA mh.ek mh.ct) tr (bobOutOpt ikB spk pqsk opkSk ikAPk ek ct keys) tr)
    (hmsg : tr.at? mh.msg = some (NetE t)) (hparse : parseTrSignalMsg t = some msg)
    (hver : msg.version = messageVersion) (hlow : x25519LowOrder msg.ratchetKey = false)
    (hrs : ratchetState (bobSt0 a ikB spk ikAPk keys msg) msg.ratchetKey (rnd tr.length 32) = (st', c))
    (hcons : consumeMessageKey c msg.counter = some (seed, c'))
    (hrecv : Spqr.spqrRecv st'.spqr msg.pqRatchet spqrIdx = some (spqr', key))
    (hpq : ((tr.append (RndE 32)).append (NetE key)).at? pqH = some (NetE pq))
    (hmac : msg.mac = computeMac (trMsgKeys pq seed).macKey st'.peerIk st'.myIk msg.wire)
    (hdec : SymEnc.symDec (trMsgKeys pq seed).cipherKey (trMsgKeys pq seed).iv msg.ciphertext = some m)
    (hopkUnused : match opkSk with | none => True | some sk => (!PQXDH.opkUsedB ((tr.append (RndE 32)).append (NetE key)) b (dhPk sk)) = true)
    {stOut : TRState} (hout : { st' with recv := setRecvChain st'.recv c', spqr := spqr' } = stOut) :
    bobStartGoal tr b a kh regA mh pqH spqrIdx ikB spk pqsk opkSk ikAPk ek ct pq m seed key keys msg st' stOut c := by
  unfold bobStartGoal; subst hout; rw [Composed.bobStart_eq_inline]
  refine Runs.bind hhs (Runs.bind (Runs.receiveSignalMsg hmsg hparse hver) ?_)
  have he := Runs.ensureReceiverChain_ratchet (tr := tr) (st := bobSt0 a ikB spk ikAPk keys msg)
    (pk := msg.ratchetKey) rfl hlow
  rw [hrs] at he; refine Runs.bind he ?_; dsimp only; rw [hcons]; dsimp only; rw [hrecv]; dsimp only
  refine Runs.bind (Runs.sendMessage _ _) (Runs.bind (Runs.receiveMessage hpq)
    (Runs.bind (Runs.verifyMacAndDecrypt hmac hdec) ?_))
  (cases opkSk <;> dsimp only [bobOutOpt, ComposedRuns.bobOutOpt, Option.map]) <;>
    (first
      | refine Runs.bind (Runs.traceLength _) (Runs.bind (Runs.logEvent _ _) ?_)
      | refine Runs.bind (Runs.requireTracePredicate hopkUnused) (Runs.bind (Runs.logEvent _ _)
          (Runs.bind (Runs.traceLength _) (Runs.bind (Runs.logEvent _ _) ?_))))
  all_goals
    simp only [↓reduceIte]
    exact Runs.bind (Runs.logEvent _ _) (Runs.bind (Runs.logEvent _ _) (Runs.bind (Runs.logEvent _ _)
      (Runs.bind (Runs.traceLength _) (Runs.bind (Runs.logSkippedKeys _ _ _ _ _ _ _ _)
      (Runs.bind (Runs.logEvent _ _)
        (runs_cast (Runs.logMessageKeyAndStore _ _ _ _ _ _ _ _ _ _)
          (by rw [append_len (skipTr _ _ _ _ _ _) _, Nat.add_assoc]) rfl))))))

theorem Runs.bobStart
    (hik : tr.at? kh.ik = some (StP b { kind := .identity, sk := ikB }))
    (hspk : tr.at? kh.spk = some (StP b { kind := .signedPrekey, sk := spk }))
    (hpqk : tr.at? kh.pqspk = some (StP b { kind := .pqPrekey, sk := pqsk })) (hopk : kh.opk = none)
    (hreg : tr.at? regA = some (EvP (.IdentityRegistered a ikAPk vkA honest)))
    (hek : tr.at? mh.ek = some (NetE ek)) (hct : tr.at? mh.ct = some (NetE ct)) (hcan : isCanonicalKey ek = true)
    (hagree : bobAgreement ikB spk pqsk none ikAPk ek ct = some keys) (hmsg : tr.at? mh.msg = some (NetE t))
    (hparse : parseTrSignalMsg t = some msg) (hver : msg.version = messageVersion)
    (hlow : x25519LowOrder msg.ratchetKey = false)
    (hrs : ratchetState (bobSt0 a ikB spk ikAPk keys msg) msg.ratchetKey (rnd tr.length 32) = (st', c))
    (hcons : consumeMessageKey c msg.counter = some (seed, c'))
    (hrecv : Spqr.spqrRecv st'.spqr msg.pqRatchet spqrIdx = some (spqr', key))
    (hpq : ((tr.append (RndE 32)).append (NetE key)).at? pqH = some (NetE pq))
    (hmac : msg.mac = computeMac (trMsgKeys pq seed).macKey st'.peerIk st'.myIk msg.wire)
    (hdec : SymEnc.symDec (trMsgKeys pq seed).cipherKey (trMsgKeys pq seed).iv msg.ciphertext = some m)
    {stOut : TRState} (hout : { st' with recv := setRecvChain st'.recv c', spqr := spqr' } = stOut) :
    bobStartGoal tr b a kh regA mh pqH spqrIdx ikB spk pqsk none ikAPk ek ct pq m seed key keys msg st' stOut c :=
  Runs.bobStart_of_hs (opkSk := none) (Runs.bobHandshake hik hspk hpqk hopk hreg hek hct hcan hagree)
    hmsg hparse hver hlow hrs hcons hrecv hpq hmac hdec trivial hout

theorem Runs.bobStartOpk {oi : Nat} {opkSk : Bytes}
    (hik : tr.at? kh.ik = some (StP b { kind := .identity, sk := ikB }))
    (hspk : tr.at? kh.spk = some (StP b { kind := .signedPrekey, sk := spk }))
    (hpqk : tr.at? kh.pqspk = some (StP b { kind := .pqPrekey, sk := pqsk })) (hopkEq : kh.opk = some oi)
    (hopk : tr.at? oi = some (StP b { kind := .oneTimePrekey, sk := opkSk }))
    (hreg : tr.at? regA = some (EvP (.IdentityRegistered a ikAPk vkA honest)))
    (hek : tr.at? mh.ek = some (NetE ek)) (hct : tr.at? mh.ct = some (NetE ct)) (hcan : isCanonicalKey ek = true)
    (hagree : bobAgreement ikB spk pqsk (some opkSk) ikAPk ek ct = some keys) (hmsg : tr.at? mh.msg = some (NetE t))
    (hparse : parseTrSignalMsg t = some msg) (hver : msg.version = messageVersion)
    (hlow : x25519LowOrder msg.ratchetKey = false)
    (hrs : ratchetState (bobSt0 a ikB spk ikAPk keys msg) msg.ratchetKey (rnd tr.length 32) = (st', c))
    (hcons : consumeMessageKey c msg.counter = some (seed, c'))
    (hrecv : Spqr.spqrRecv st'.spqr msg.pqRatchet spqrIdx = some (spqr', key))
    (hpq : ((tr.append (RndE 32)).append (NetE key)).at? pqH = some (NetE pq))
    (hmac : msg.mac = computeMac (trMsgKeys pq seed).macKey st'.peerIk st'.myIk msg.wire)
    (hdec : SymEnc.symDec (trMsgKeys pq seed).cipherKey (trMsgKeys pq seed).iv msg.ciphertext = some m)
    (hopkUnused : (!PQXDH.opkUsedB ((tr.append (RndE 32)).append (NetE key)) b (dhPk opkSk)) = true)
    {stOut : TRState} (hout : { st' with recv := setRecvChain st'.recv c', spqr := spqr' } = stOut) :
    bobStartGoal tr b a kh regA mh pqH spqrIdx ikB spk pqsk (some opkSk) ikAPk ek ct pq m seed key keys msg st' stOut c :=
  Runs.bobStart_of_hs (opkSk := some opkSk)
    (Runs.bobHandshakeOpt (opkSk := some opkSk) hik hspk hpqk (by rw [hopkEq]; exact hopk) hreg hek hct hcan hagree)
    hmsg hparse hver hlow hrs hcons hrecv hpq hmac hdec hopkUnused hout

end BobStart

/-! ## PKI and Prekey Upload `Runs` Combinators -/

@[expose] def registerIdentityTr (tr : ExecTrace) (p : Participant) : ExecTrace :=
  let ik := rnd tr.length 32
  ((((tr.append (RndE 32)).append (EvP (.IdentityRegistered p (dhPk ik) (Signature.vk ik) true))).append
    (NetE (dhPk ik))).append (NetE (Signature.vk ik))).append (StP p { kind := .identity, sk := ik })

theorem Runs.registerIdentity {tr : ExecTrace} {p : Participant} (hunreg : (!PQXDH.isRegisteredB tr p) = true) :
    Runs (PQXDH.registerIdentity p) tr (tr.length + 4) (registerIdentityTr tr p) := by
  unfold PQXDH.registerIdentity
  exact Runs.bind (Runs.requireTracePredicate hunreg) (Runs.bind (Runs.genRand _ _)
    (Runs.bind (Runs.logEvent _ _) (Runs.bind (Runs.sendMessage _ _) (Runs.bind (Runs.sendMessage _ _)
      (runs_cast (runs_storeLocal _ _ _) (by simp only [NetE, append_len, Nat.add_assoc]) rfl)))))

@[expose] def genSignedPrekeyTr (tr : ExecTrace) (b : Participant) (ik : Bytes) : ExecTrace :=
  let spk := rnd tr.length 32
  let nonce := rnd (tr.length + 1) 64
  (((((tr.append (RndE 32)).append (RndE 64)).append (EvP (.SignedPrekeyPublished b (dhPk spk)))).append
    (StP b { kind := .signedPrekey, sk := spk })).append (NetE (dhPk spk))).append
    (NetE (Signature.sign ik nonce (encodeEC (dhPk spk))))

theorem Runs.genSignedPrekey {tr : ExecTrace} {b : Participant} {idH : Nat} {ik : Bytes}
    (hik : tr.at? idH = some (StP b { kind := .identity, sk := ik })) :
    Runs (PQXDH.genSignedPrekey b idH) tr (tr.length + 3) (genSignedPrekeyTr tr b ik) := by
  unfold PQXDH.genSignedPrekey
  refine Runs.bind (Runs.getKey hik) (Runs.bind (Runs.genRand _ _) (Runs.bind (Runs.genRand _ _)
    (Runs.bind (Runs.logEvent _ _) (Runs.bind (runs_storeLocal _ _ _)
    (Runs.bind (Runs.sendMessage _ _) (Runs.bind (Runs.sendMessage _ _) ?_))))))
  simpa only [genSignedPrekeyTr, RndE, EvP, NetE, StP, append_len, Nat.add_assoc] using Runs.pure _ _

@[expose] def genPQPrekeyTr (tr : ExecTrace) (b : Participant) (ik : Bytes) : ExecTrace :=
  let pqsk := rnd tr.length 64
  let nonce := rnd (tr.length + 1) 64
  (((((tr.append (RndE 64)).append (RndE 64)).append (EvP (.PQPrekeyPublished b (kemPk pqsk)))).append
    (StP b { kind := .pqPrekey, sk := pqsk })).append (NetE (kemPk pqsk))).append
    (NetE (Signature.sign ik nonce (encodeKEM (kemPk pqsk))))

theorem Runs.genPQPrekey {tr : ExecTrace} {b : Participant} {idH : Nat} {ik : Bytes}
    (hik : tr.at? idH = some (StP b { kind := .identity, sk := ik })) :
    Runs (PQXDH.genPQPrekey b idH) tr (tr.length + 3) (genPQPrekeyTr tr b ik) := by
  unfold PQXDH.genPQPrekey
  refine Runs.bind (Runs.getKey hik) (Runs.bind (Runs.genRand _ _) (Runs.bind (Runs.genRand _ _)
    (Runs.bind (Runs.logEvent _ _) (Runs.bind (runs_storeLocal _ _ _)
    (Runs.bind (Runs.sendMessage _ _) (Runs.bind (Runs.sendMessage _ _) ?_))))))
  simpa only [genPQPrekeyTr, RndE, EvP, NetE, StP, append_len, Nat.add_assoc] using Runs.pure _ _

@[expose] def genOneTimePrekeyTr (tr : ExecTrace) (b : Participant) : ExecTrace :=
  let opk := rnd tr.length 32
  (((tr.append (RndE 32)).append (EvP (.OneTimePrekeyPublished b (dhPk opk)))).append
    (StP b { kind := .oneTimePrekey, sk := opk })).append (NetE (dhPk opk))

theorem Runs.genOneTimePrekey (tr : ExecTrace) (b : Participant) :
    Runs (PQXDH.genOneTimePrekey b) tr (tr.length + 2) (genOneTimePrekeyTr tr b) := by
  unfold PQXDH.genOneTimePrekey
  refine Runs.bind (Runs.genRand _ _) (Runs.bind (Runs.logEvent _ _)
    (Runs.bind (runs_storeLocal _ _ _) (Runs.bind (Runs.sendMessage _ _) ?_)))
  simpa only [genOneTimePrekeyTr, RndE, EvP, NetE, StP, append_len, Nat.add_assoc] using Runs.pure _ _

/-! ## Reachability of single steps -/

theorem reach_of_runs {α : Type} {x : Traceful α} {tr tr' : ExecTrace} {a : α}
    (h : Runs x tr a tr') (hr : ((x.run tr).2.val).Reachable reachability) :
    tr'.Reachable reachability := h.2 ▸ hr

private theorem reach_step (c : DY.ReachabilityConfig) [DY.ReachabilityConfig.HasStep c reachability]
    {tr : ExecTrace} (h : tr.Reachable reachability) (x : c.Input) (hp : c.PreCond x tr := by trivial) :
    ((c.step x).2.run tr).2.val.Reachable reachability :=
  (Traceful.PreservesReachability_base c reachability x tr h hp).1

section ReachableSteps
variable {tr : ExecTrace} (h : tr.Reachable reachability)
include h

theorem sendMessage_reachable {m : Bytes} (hm : m.AttackerKnows tr) :
    (tr.append (NetE m)).Reachable reachability := by
  have hr := reach_step Network.reachability h m hm
  dsimp only [Network.reachability] at hr
  rwa [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_mk] at hr

theorem registerIdentity_reachable {p : Participant} :
    ((PQXDH.registerIdentity p).run tr).2.val.Reachable reachability :=
  reach_step PQXDH.registerIdentity.reachability h p

theorem registerCorruptIdentity_reachable {p : Participant} {skIdx : Nat} :
    ((PQXDH.registerCorruptIdentity p skIdx).run tr).2.val.Reachable reachability :=
  reach_step PQXDH.registerCorruptIdentity.reachability h (p, skIdx)

theorem genSignedPrekey_reachable {b : Participant} {i : Nat} :
    ((PQXDH.genSignedPrekey b i).run tr).2.val.Reachable reachability :=
  reach_step PQXDH.genSignedPrekey.reachability h (b, i)

theorem genPQPrekey_reachable {b : Participant} {i : Nat} :
    ((PQXDH.genPQPrekey b i).run tr).2.val.Reachable reachability :=
  reach_step PQXDH.genPQPrekey.reachability h (b, i)

theorem genOneTimePrekey_reachable {b : Participant} :
    ((PQXDH.genOneTimePrekey b).run tr).2.val.Reachable reachability :=
  reach_step PQXDH.genOneTimePrekey.reachability h b

theorem aliceStart_reachable {a b : Participant} {i r : Nat} {bh : BundleHandles} :
    ((Composed.aliceStart a b i r bh).run tr).2.val.Reachable reachability :=
  reach_step aliceStart.reachability h (a, b, i, r, bh)

theorem bobStart_reachable {b a : Participant} {kh : BobKeyHandles} {r : Nat}
    {mh : PreKeyMsgHandles} {pqIdx : Nat} {i : UInt32} :
    ((Composed.bobStart b a kh r mh pqIdx i).run tr).2.val.Reachable reachability :=
  reach_step bobStart.reachability h (b, a, kh, r, mh, pqIdx, i)

theorem messageEncrypt_reachable {me : Participant} {stateIdx coinsLen pqIdx : Nat}
    (hcur : TripleRatchet.isCurrentSnapshot tr stateIdx = true := by decide) :
    ((TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx).run tr).2.val.Reachable reachability :=
  reach_step TripleRatchet.messageEncrypt.reachability h (me, stateIdx, coinsLen, pqIdx) hcur

theorem messageDecrypt_reachable {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hcur : TripleRatchet.isCurrentSnapshot tr stateIdx = true := by decide) :
    ((TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr).2.val.Reachable reachability :=
  reach_step TripleRatchet.messageDecrypt.reachability h (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) hcur

theorem exposeKey_reachable {me : Participant} {stateIdx : Nat} {k : KeyComponent} :
    ((TripleRatchet.exposeKey me stateIdx k).run tr).2.val.Reachable reachability :=
  reach_step TripleRatchet.exposeKey.reachability h (me, stateIdx, k)

theorem exposeSpqr_reachable {me : Participant} {stateIdx : Nat} :
    ((TripleRatchet.exposeSpqr me stateIdx).run tr).2.val.Reachable reachability :=
  reach_step TripleRatchet.exposeSpqr.reachability h (me, stateIdx)

theorem exposeSkipped_reachable {skippedKeyEventIdx : Nat} :
    ((TripleRatchet.exposeSkipped skippedKeyEventIdx).run tr).2.val.Reachable reachability :=
  reach_step TripleRatchet.exposeSkipped.reachability h skippedKeyEventIdx

theorem compromiseIK_reachable {p : Participant} {stateIdx : Nat} :
    ((PQXDH.compromiseIK p stateIdx).run tr).2.val.Reachable reachability :=
  reach_step PQXDH.compromiseIK.reachability h (p, stateIdx)

theorem compromiseSPK_reachable {b : Participant} {stateIdx : Nat} :
    ((PQXDH.compromiseSPK b stateIdx).run tr).2.val.Reachable reachability :=
  reach_step PQXDH.compromiseSPK.reachability h (b, stateIdx)

theorem compromisePQSPK_reachable {b : Participant} {stateIdx : Nat} :
    ((PQXDH.compromisePQSPK b stateIdx).run tr).2.val.Reachable reachability :=
  reach_step PQXDH.compromisePQSPK.reachability h (b, stateIdx)

theorem compromiseOPK_reachable {b : Participant} {stateIdx : Nat} :
    ((PQXDH.compromiseOPK b stateIdx).run tr).2.val.Reachable reachability :=
  reach_step PQXDH.compromiseOPK.reachability h (b, stateIdx)

theorem breakDH_reachable : (PQXDH.breakDH.run tr).2.val.Reachable reachability :=
  reach_step PQXDH.breakDH.reachability h ()

theorem breakKEM_reachable : (PQXDH.breakKEM.run tr).2.val.Reachable reachability :=
  reach_step PQXDH.breakKEM.reachability h ()

theorem invertDH_reachable {pkIdx : Nat} :
    ((PQXDH.invertDH pkIdx).run tr).2.val.Reachable reachability :=
  reach_step PQXDH.invertDH.reachability h pkIdx

theorem invertKEM_reachable {pkIdx : Nat} :
    ((PQXDH.invertKEM pkIdx).run tr).2.val.Reachable reachability :=
  reach_step PQXDH.invertKEM.reachability h pkIdx

end ReachableSteps

theorem knows_seed {tr : ExecTrace} {ck : Bytes} {i : Nat} (h : tr.MessageSentAt ck i) :
    (kdfCk ck).2.AttackerKnows tr :=
  KdfExtract.attacker_knows_kdfExtract _ _ _ (Trace.MessageSentAt_implies_AttackerKnows _ _ _ h)
    (Literal.attacker_knows_literalToBytes _ _)

/-! ## Shared Trace-Builder Algebra (`aliceTr`, `encTr`, `expose*`, `skipTr`) -/

theorem skipTr_zero (tr : ExecTrace) (s : SessionInfo) (pk : Bytes) (c : RecvChain)
    (src : Nat) (n : UInt32) (hz : n.toNat - c.index.toNat = 0) : skipTr tr s pk c src n = tr := by
  dsimp only [skipTr]; rw [hz]; simp only [TripleRatchet.logSkippedKeys, Traceful.run_pure]

theorem skipTr_one (tr : ExecTrace) (s : SessionInfo) (pk : Bytes) (c : RecvChain)
    (src : Nat) (n : UInt32) (h1 : n.toNat - c.index.toNat = 1) :
    skipTr tr s pk c src n = tr.append (EvT (.SkippedKeyStored s pk c.index (kdfCk c.chainKey).2 c.rIdx src)) := by
  dsimp only [skipTr]; rw [h1]
  simp only [TripleRatchet.logSkippedKeys, DY.ProtocolEvent.logEvent_eq_1,
    DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]

section AliceTrAlgebra
variable (tr : ExecTrace) (a b : Participant) (ikA ikBPk spkPk pqPk : Bytes)

theorem aliceTrOpt_le (opkPk : Option Bytes) : tr ≤ aliceTrOpt tr a b ikA ikBPk spkPk pqPk opkPk := by
  dsimp only [aliceTrOpt]; dy_le

@[dylean_trace_simps] theorem aliceTrOpt_len (opkPk : Option Bytes) :
    (aliceTrOpt tr a b ikA ikBPk spkPk pqPk opkPk).length = tr.length + 9 := by
  simp only [aliceTrOpt, append_len]

@[dylean_trace_simps] theorem aliceTr_len :
    (aliceTr tr a b ikA ikBPk spkPk pqPk).length = tr.length + 9 :=
  aliceTrOpt_len tr a b ikA ikBPk spkPk pqPk none

theorem evIdxOf_aliceTrOpt_false (opkPk : Option Bytes) (p : PQXDHEvent → Bool)
    (hp : ∀ ikA' ikB' spk' pq' opk' ek' ct' ks', p (.AliceDone a b ikA' ikB' spk' pq' opk' ek' ct' ks') = false := by
      intros; rfl) :
    evIdxOf PQXDHEvent (aliceTrOpt tr a b ikA ikBPk spkPk pqPk opkPk) p = evIdxOf PQXDHEvent tr p := by
  dsimp only [aliceTrOpt]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ (hp _ _ _ _ _ _ _ _)]; dy_ev_peel

end AliceTrAlgebra

theorem encTr_pq_pre (tr : ExecTrace) (st : TRState) (pq : Bytes) {n2 : Nat}
    (hpq : (Spqr.spqrSend st.spqr (rnd (tr.length + 1) 32)).2.1 = pq) (h2 : tr.length + 2 = n2) :
    (((tr.append (RndE 32)).append (RndE 32)).append
      (NetE (Spqr.spqrSend st.spqr (rnd (tr.length + 1) 32)).2.1)).at? n2 = some (NetE pq) := by
  subst h2; rw [hpq]; dy_at []

section EncTrAlgebra
variable (tr : ExecTrace) (me : Participant) (stH : Nat) (st : TRState)

@[dylean_trace_simps] theorem encTr_len (pq : Bytes) : (encTr tr me stH st pq).length = tr.length + 7 := by
  simp only [encTr, append_len]

theorem encTr_le (pq : Bytes) : tr ≤ encTr tr me stH st pq := by
  dsimp only [encTr]; dy_le

theorem encTr_pq_at (pq pq0 : Bytes) {n2 : Nat}
    (hpq0 : (Spqr.spqrSend st.spqr (rnd (tr.length + 1) 32)).2.1 = pq0) (h2 : tr.length + 2 = n2) :
    (encTr tr me stH st pq).at? n2 = some (NetE pq0) := by
  dsimp only [encTr]; exact at?_mono (by dy_le) (encTr_pq_pre tr st pq0 hpq0 h2)

theorem encTr_mk_at (pq mk : Bytes) {n4 : Nat} (hmk : (kdfCk st.cks).2 = mk) (h4 : tr.length + 4 = n4) :
    (encTr tr me stH st pq).at? n4 =
      some (EvT (.MessageKey (st.sessionInfo me) .sender mk pq st.ns st.rIdx stH)) := by
  subst h4; subst hmk; dsimp only [encTr]; dy_at []

theorem encTr_st_at (st' : TRState) (pq : Bytes) {n5 : Nat}
    (hst' : encSt st (rnd (tr.length + 1) 32) = st') (h5 : tr.length + 5 = n5) :
    (encTr tr me stH st pq).at? n5 = some (StT me st') := by
  subst h5; subst hst'; dsimp only [encTr]; dy_at []

theorem encTr_msg_at (coins pq m : Bytes) {n6 : Nat} (hm : rnd tr.length 32 = m)
    (hc : rnd (tr.length + 1) 32 = coins) (h6 : tr.length + 6 = n6) :
    (encTr tr me stH st pq).at? n6 = some (NetE (encMsg st coins pq m)) := by
  subst h6; subst hm; subst hc; dsimp only [encTr]; dy_at []

theorem isCurrentSnapshot_encTr_self (pq : Bytes) {n5 : Nat} (h5 : tr.length + 5 = n5) :
    TripleRatchet.isCurrentSnapshot (encTr tr me stH st pq) n5 = true := by
  subst h5; dsimp only [encTr]
  exact isCurrentSnapshot_append_non_st _ rfl (isCurrentSnapshot_append_self _ _ _ (by dy_trace_simp))

theorem evIdxOf_encTr_pq (pq : Bytes) (p : PQXDHEvent → Bool) :
    evIdxOf PQXDHEvent (encTr tr me stH st pq) p = evIdxOf PQXDHEvent tr p := by
  dsimp only [encTr]; dy_ev_peel

end EncTrAlgebra

theorem isCurrentSnapshot_encTr_ne {tr : ExecTrace} {me me' : Participant}
    {st st' : TRState} {stH k : Nat} {pq : Bytes} (hst : tr.at? k = some (StT me st))
    (hne : (me' != me) = true) (hcur : TripleRatchet.isCurrentSnapshot tr k = true) :
    TripleRatchet.isCurrentSnapshot (encTr tr me' stH st' pq) k = true := by
  dsimp only [encTr]
  refine isCurrentSnapshot_append_non_st _ rfl (isCurrentSnapshot_append_st_ne (at?_mono (by dy_le) hst) hne ?_)
  dy_cur_non_st hcur

section ExposeAlgebra
variable {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2] (tr : ExecTrace) (e1 : E1) (e2 : E2)

theorem expose_le : tr ≤ (tr.append e1).append e2 := by dy_le

@[dylean_trace_simps] theorem expose_len : ((tr.append e1).append e2).length = tr.length + 2 := by
  dy_trace_simp

theorem expose_ev_at {n0 : Nat} (h0 : tr.length = n0) : ((tr.append e1).append e2).at? n0 = some e1 := by
  subst h0; dy_at []

end ExposeAlgebra

theorem expose_net_at {E1 : Type} [ExecTraceTypes.Has E1]
    (tr : ExecTrace) (e1 : E1) (k : Bytes) {n1 : Nat} (h1 : tr.length + 1 = n1) :
    ((tr.append e1).append (NetE k)).at? n1 = some (NetE k) := by
  subst h1; dy_at []

end

end Symbolic.Proofs.Tests.Shared.Composed.Runs
