/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStepStart -- proof-setup: allow-public-import
public import DyLeanLemmas.DY.Trace.Manipulation
public import DyLeanLemmas.DY.Actions.ProtocolEvent
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.Swarm.COMPOSED.CompPresBob
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.BobSessionSidInv
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshDecA
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStepBobSid
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Receiver Freshness Preservation Across Responder Start

Proves `trRecvFreshAll_snoc_bobStart`: `Move.bobStart` preserves `TRRecvFreshAll r₀` whenever
its newly derived session descriptor has no prior receiver events or stored snapshots on the
pre-step trace.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.TR

open DY.DiffieHellman (dhPk)
open DY.Libsignal.PQXDH (BobKeyHandles bobHandshake PQXDHEvent)
open DY.Libsignal.TripleRatchet (SessionInfo RecvChain setRecvChain consumeMessageKey TRState TREvent)
open Symbolic.Swarm.COMPOSED.CompTrace (run_bind_snd RndE NetE PQEvE TREvE CEvE
  bind_receiveMessage_at)
open Symbolic.Swarm.COMPOSED.CompInv.CompPresBob (bind_ensureReceiverChain_bobInitSt
  bobRatchetedSt bobRatchetedChain bind_verifyMacAndDecrypt_at run_logSkippedKeys_bind_snd)
open Symbolic.Swarm.COMPOSED.CompPresTRExp (run_sendMessage_bind_snd
  run_logEvent_bind_snd run_logMessageKeyAndStore_snd)
open Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP (bind_receiveSignalMsg_at run_traceLength_bind_snd)
open Symbolic.Swarm.CREF.TR.RecvDec (StEntry TREntry at?_append_non_entry
  isCurrentSnapshot_append_non_st getLocalState_fst)

cref_open

private def rfs_BEv (s : SessionInfo) (pk : DY.Bytes) (N : UInt32) (tr : ExecTrace) : Prop :=
  (∀ seed pqSalt n r pIdx i, tr.EventLoggedAt (TREvent.MessageKey s .receiver seed pqSalt n r pIdx) i →
    r = 2 ∧ n ≤ N) ∧
  (∀ pk' n seed r srcIdx i, tr.EventLoggedAt (TREvent.SkippedKeyStored s pk' n seed r srcIdx) i →
    r = 2 ∧ n < N ∧ pk' = pk)

private def rfs_BInv (r₀ : ProtocolSetup) (s : SessionInfo) (pk : DY.Bytes) (N : UInt32)
    (tr : ExecTrace) : Prop :=
  rfs_RF r₀ tr ∧ rfs_NoStored tr s ∧ rfs_BEv s pk N tr

private theorem rfs_consumeMessageKey_bound {c c' : RecvChain} {n : UInt32} {seed : DY.Bytes}
    (h : consumeMessageKey c n = some (seed, c')) : n.toNat + 1 < 2 ^ 32 := by
  unfold consumeMessageKey at h
  split at h; · nomatch h
  split at h; · nomatch h
  split at h
  · nomatch h
  · next hne =>
    have hlt := n.toNat_lt
    have : n.toNat ≠ 2 ^ 32 - 1 := fun hEq =>
      hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hEq))
    omega

private theorem rfs_fresh_of_BEv {tr : ExecTrace} {p : Participant} {st : TRState} {pk : DY.Bytes}
    {N : UInt32} {c' : RecvChain} (hev : rfs_BEv (st.sessionInfo p) pk N tr)
    (hrecv : st.recv = [c']) (hrIdx : st.rIdx = 2) (hc'r : c'.rIdx = 2) (hc'k : c'.ratchetKey = pk)
    (hc'i : c'.index = N + 1) (hN : N.toNat + 1 < 2 ^ 32) :
    TRRecvCountersFresh tr p st ∧ TRSkippedRIdxChainRel tr p st := by
  obtain ⟨hmk, hsk⟩ := hev
  have hsucc : (N + 1).toNat = N.toNat + 1 := by rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt hN
  have hle_lt : ∀ n : UInt32, n ≤ N → n < c'.index := fun n hn => by
    rw [hc'i, UInt32.lt_iff_toNat_lt, hsucc]; rw [UInt32.le_iff_toNat_le] at hn; omega
  have hlt_lt : ∀ n : UInt32, n < N → n < c'.index := fun n hn => by
    rw [hc'i, UInt32.lt_iff_toNat_lt, hsucc]; rw [UInt32.lt_iff_toNat_lt] at hn; omega
  refine ⟨⟨fun c hc => ?_, fun _ _ _ _ _ i hl => by have := (hmk _ _ _ _ _ i hl).1; omega,
      fun _ _ _ _ _ i hl => by have := (hsk _ _ _ _ _ i hl).1; omega,
      fun c hc => by rw [hrecv, List.mem_singleton] at hc; subst hc; omega,
      by rw [hrecv]; simp⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ => by rw [(hsk _ _ _ _ _ _ h₁).2.2, (hsk _ _ _ _ _ _ h₂).2.2],
    fun c hc _ _ _ _ _ hl => by
      rw [hrecv, List.mem_singleton] at hc; subst hc; rw [(hsk _ _ _ _ _ _ hl).2.2, hc'k]⟩
  rw [hrecv, List.mem_singleton] at hc; subst hc
  exact ⟨fun _ _ _ _ i hl => hle_lt _ (hmk _ _ _ _ _ i hl).2,
    fun _ _ _ _ i hl => hlt_lt _ (hsk _ _ _ _ _ i hl).2.1⟩

private theorem rfs_BInv_append_non {r₀ : ProtocolSetup} {s : SessionInfo} {pk : DY.Bytes}
    {N : UInt32} {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} (e : E)
    (hnone_st : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option StEntry) = none)
    (hnone_tr : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    (h : rfs_BInv r₀ s pk N tr) : rfs_BInv r₀ s pk N (tr.append e) := by
  obtain ⟨hrf, hns, hmk, hsk⟩ := h
  have hev : ∀ (ev : TREvent) i, (tr.append e).EventLoggedAt ev i → tr.EventLoggedAt ev i := fun _ i hl => by
    simp only [DY.Trace.EventLoggedAt_eq_1] at hl ⊢; rwa [at?_append_non_entry tr e hnone_tr i] at hl
  refine ⟨rfs_RF_append_non e hnone_st hnone_tr hrf, fun q j st hget => ?_,
    fun _ _ _ _ _ i hl => hmk _ _ _ _ _ i (hev _ i hl),
    fun _ _ _ _ _ i hl => hsk _ _ _ _ _ i (hev _ i hl)⟩
  rw [getLocalState_fst, at?_append_non_entry tr e hnone_st, ← getLocalState_fst] at hget
  exact hns q j st hget

private theorem rfs_BInv_append_tr {r₀ : ProtocolSetup} {s : SessionInfo} {pk : DY.Bytes}
    {N : UInt32} {tr : ExecTrace} (ev₀ : TREvent)
    (hmk : ∀ s' seed pqSalt n r pIdx,
      ev₀ = TREvent.MessageKey s' .receiver seed pqSalt n r pIdx → s' = s ∧ r = 2 ∧ n ≤ N)
    (hsk : ∀ s' pk' n seed r srcIdx,
      ev₀ = TREvent.SkippedKeyStored s' pk' n seed r srcIdx → s' = s ∧ r = 2 ∧ n < N ∧ pk' = pk)
    (h : rfs_BInv r₀ s pk N tr) : rfs_BInv r₀ s pk N (tr.append (⟨ev₀⟩ : TREntry)) := by
  obtain ⟨hrf, hns, hbm, hbs⟩ := h
  refine ⟨fun q idx st hq hget hcur => ?_, fun q j st hget => ?_, fun _ _ _ _ _ i hl => ?_,
    fun _ _ _ _ _ i hl => ?_⟩
  · rw [getLocalState_fst, at?_append_non_entry _ _ rfl, ← getLocalState_fst] at hget
    rw [isCurrentSnapshot_append_non_st _ _ rfl] at hcur
    obtain ⟨hcf, hskr⟩ := hrf q idx st hq hget hcur
    have hne := hns q idx st hget
    have hmk' : ∀ seed pqSalt n r pIdx i,
        (tr.append (⟨ev₀⟩ : TREntry)).EventLoggedAt
          (TREvent.MessageKey (st.sessionInfo q) .receiver seed pqSalt n r pIdx) i →
        tr.EventLoggedAt (TREvent.MessageKey (st.sessionInfo q) .receiver seed pqSalt n r pIdx) i := by
      intro _ _ _ _ _ i hl
      rcases (eventLoggedAt_append_trEntry_iff tr _ _ i).mp hl with hl | ⟨_, he⟩
      · exact hl
      · exact absurd (hmk _ _ _ _ _ _ he).1 hne
    have hsk' : ∀ pk' n seed r srcIdx i,
        (tr.append (⟨ev₀⟩ : TREntry)).EventLoggedAt
          (TREvent.SkippedKeyStored (st.sessionInfo q) pk' n seed r srcIdx) i →
        tr.EventLoggedAt (TREvent.SkippedKeyStored (st.sessionInfo q) pk' n seed r srcIdx) i := by
      intro _ _ _ _ _ i hl
      rcases (eventLoggedAt_append_trEntry_iff tr _ _ i).mp hl with hl | ⟨_, he⟩
      · exact hl
      · exact absurd (hsk _ _ _ _ _ _ he).1 hne
    exact ⟨trRecvCountersFresh_of_imp (fun _ _ _ _ _ _ => hmk' _ _ _ _ _ _)
        (fun _ _ _ _ _ _ => hsk' _ _ _ _ _ _) hcf,
      trSkippedRIdxChainRel_of_imp (fun _ _ _ _ _ _ => hsk' _ _ _ _ _ _) hskr⟩
  · rw [getLocalState_fst, at?_append_non_entry _ _ rfl, ← getLocalState_fst] at hget
    exact hns q j st hget
  · rcases (eventLoggedAt_append_trEntry_iff tr _ _ i).mp hl with hl | ⟨_, he⟩
    · exact hbm _ _ _ _ _ i hl
    · exact (hmk _ _ _ _ _ _ he).2
  · rcases (eventLoggedAt_append_trEntry_iff tr _ _ i).mp hl with hl | ⟨_, he⟩
    · exact hbs _ _ _ _ _ i hl
    · exact (hsk _ _ _ _ _ _ he).2

private theorem rfs_binv_logSkippedKeys {r₀ : ProtocolSetup} {s : SessionInfo} {pk : DY.Bytes}
    {N : UInt32} (srcIdx : Nat) : ∀ (k : Nat) (ck : DY.Bytes) (n : UInt32) (tr : ExecTrace),
      n.toNat + k ≤ N.toNat → rfs_BInv r₀ s pk N tr →
      rfs_BInv r₀ s pk N ((DY.Libsignal.TripleRatchet.logSkippedKeys s pk 2 srcIdx ck n k).run tr).2.val
  | 0, _, _, tr, _, h => by unfold DY.Libsignal.TripleRatchet.logSkippedKeys; rw [Traceful.run_pure]; exact h
  | k + 1, ck, n, tr, hk, h => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys
    rw [run_logEvent_bind_snd (Ev := TREvent)]
    have hNlt := N.toNat_lt
    have h1 : (1 : UInt32).toNat = 1 := rfl
    have hsucc : (n + 1).toNat = n.toNat + 1 := by
      rw [UInt32.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
    have hlt : n < N := UInt32.lt_iff_toNat_lt.mpr (by omega)
    refine rfs_binv_logSkippedKeys srcIdx k _ (n + 1) _ (by rw [hsucc]; omega)
      (rfs_BInv_append_tr _ (fun _ _ _ _ _ _ he => by cases he)
        (fun _ _ _ _ _ _ he => by cases he; exact ⟨rfl, rfl, hlt, rfl⟩) h)

theorem rfs_RF_bobStart (r₀ : ProtocolSetup) (T : ExecTrace) (b a : Participant) (kh : BobKeyHandles)
    (regIdxA : Nat) (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32)
    (hrf : rfs_RF r₀ T) (hB : ∀ o,
      ((bobHandshake b a kh regIdxA mh.ek mh.ct).run T).1 = some o →
      ∀ (rkey : DY.Bytes),
        let s : SessionInfo := ⟨DY.Concat.concat (DY.X25519.normalizeX25519Key rkey) o.keys.rk, false, b, a⟩
        rfs_NoRecvEv T s ∧ rfs_NoStored T s) :
    rfs_RF r₀ ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run T).2.val := by
  sym_zeta_simp [DY.Libsignal.Composed.bobStart_eq_inline]
  rw [run_bind_snd]
  rcases ho : ((bobHandshake b a kh regIdxA mh.ek mh.ct).run T).1 with _ | o
  · dsimp only; rw [bobHandshake_run_snd]; exact hrf
  dsimp only; rw [bobHandshake_run_snd]
  refine bind_receiveSignalMsg_at mh.msg T hrf fun _ msg _ _ _ => ?_
  obtain ⟨hno, hns⟩ := hB o ho msg.ratchetKey
  let s : SessionInfo := ⟨DY.Concat.concat (DY.X25519.normalizeX25519Key msg.ratchetKey) o.keys.rk, false, b, a⟩
  have hB0 : rfs_BInv r₀ s msg.ratchetKey msg.counter T :=
    ⟨hrf, hns, fun _ _ _ _ _ i hl => (hno.1 _ _ _ _ _ i hl).elim,
      fun _ _ _ _ _ i hl => (hno.2 _ _ _ _ _ i hl).elim⟩
  refine bind_ensureReceiverChain_bobInitSt (Inv := rfs_RF r₀)
    a o.ikB o.ikA o.keys o.spkSk msg.ratchetKey T hrf fun _ => ?_
  dsimp only
  let dhs := Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd T.length 32
  let st := bobRatchetedSt a o.ikB o.ikA o.keys o.spkSk msg.ratchetKey dhs
  let c := bobRatchetedChain o.keys msg.ratchetKey o.spkSk
  have hB1 : rfs_BInv r₀ s msg.ratchetKey msg.counter (T.append (RndE 32)) :=
    rfs_BInv_append_non (RndE 32) rfl rfl hB0
  rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
  · dsimp only; rw [Traceful.run_failure]; exact hB1.1
  dsimp only
  rcases hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
  · dsimp only; rw [Traceful.run_failure]; exact hB1.1
  dsimp only; rw [run_sendMessage_bind_snd]
  have hB2 := rfs_BInv_append_non (NetE key) rfl rfl hB1
  refine bind_receiveMessage_at pqIdx _ hB2.1 fun pqSalt _ _ =>
    bind_verifyMacAndDecrypt_at st msg pqSalt seed _ hB2.1 fun m _ => ?_
  have hcommit : ∀ (opk0 : Option DY.Bytes) (tr_pre : ExecTrace),
      rfs_BInv r₀ s msg.ratchetKey msg.counter tr_pre →
      rfs_RF r₀ (((do
        let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
        ProtocolEvent.logEvent (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk opk0 o.ek o.ct o.keys)
        ProtocolEvent.logEvent (TREvent.DHRatchet b st.peer msg.ratchetKey (dhPk st.dhs))
        ProtocolEvent.logEvent (TREvent.HonestDH (st.sessionInfo b) st.dhs (st.rIdx - 2))
        ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (st.sessionInfo b) doneIdx)
        let skipped := msg.counter.toNat - c.index.toNat
        let childIdx ← DY.Libsignal.TripleRatchet.traceLength
        DY.Libsignal.TripleRatchet.logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx
          (childIdx + skipped + 2) c.chainKey c.index skipped
        ProtocolEvent.logEvent (TREvent.Received b st.peer msg.ratchetKey msg.counter m)
        DY.Libsignal.TripleRatchet.logMessageKeyAndStore b (st.sessionInfo b) .receiver seed pqSalt
          msg.counter c.rIdx (childIdx + skipped + 2)
          { st with recv := setRecvChain st.recv c', spqr := spqr' }).run tr_pre).2.val) := by
    intro opk0 tr_pre hBp
    rw [run_traceLength_bind_snd, run_logEvent_bind_snd (Ev := PQXDHEvent),
      run_logEvent_bind_snd (Ev := TREvent), run_logEvent_bind_snd (Ev := TREvent),
      run_logEvent_bind_snd (Ev := ComposedEvent), run_traceLength_bind_snd,
      run_logSkippedKeys_bind_snd, run_logEvent_bind_snd (Ev := TREvent),
      run_logMessageKeyAndStore_snd]
    obtain ⟨hidx, hck, hcr, hci⟩ := consumeMessageKey_props hcons
    have hN := rfs_consumeMessageKey_bound hcons
    have hidx' : c.index.toNat ≤ msg.counter.toNat := UInt32.le_iff_toNat_le.mp hidx
    let tr1 := tr_pre.append (PQEvE (.BobDone b a o.ikB o.ikA o.spk o.pqpk opk0 o.ek o.ct o.keys))
    let tr2 := tr1.append (TREvE (.DHRatchet b st.peer msg.ratchetKey (dhPk st.dhs)))
    let tr3 := tr2.append (TREvE (.HonestDH (st.sessionInfo b) st.dhs (st.rIdx - 2)))
    let tr4 := tr3.append (CEvE (.HandshakeSession (st.sessionInfo b) tr_pre.length))
    have hB4 : rfs_BInv r₀ s msg.ratchetKey msg.counter tr4 :=
      rfs_BInv_append_non (CEvE _) rfl rfl
        (rfs_BInv_append_tr (.HonestDH (st.sessionInfo b) st.dhs (st.rIdx - 2))
          (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he)
          (rfs_BInv_append_tr (.DHRatchet b st.peer msg.ratchetKey (dhPk st.dhs))
            (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he)
            (rfs_BInv_append_non (PQEvE _) rfl rfl hBp)))
    have hB6 : rfs_BInv r₀ s msg.ratchetKey msg.counter _ :=
      rfs_BInv_append_tr (.Received b st.peer msg.ratchetKey msg.counter m)
        (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he)
        (rfs_binv_logSkippedKeys (tr4.length + (msg.counter.toNat - c.index.toNat) + 2)
          (msg.counter.toNat - c.index.toNat) c.chainKey c.index tr4 (by omega) hB4)
    have hB7 := rfs_BInv_append_tr
      (.MessageKey (st.sessionInfo b) .receiver seed pqSalt msg.counter c.rIdx
        (tr4.length + (msg.counter.toNat - c.index.toNat) + 2))
      (fun _ _ _ _ _ _ he => by cases he; exact ⟨rfl, rfl, UInt32.le_iff_toNat_le.mpr (Nat.le_refl _)⟩)
      (fun _ _ _ _ _ _ he => by cases he) hB6
    have hrecv' : setRecvChain st.recv c' = [c'] := by
      simp [st, bobRatchetedSt, setRecvChain, hck, bobRatchetedChain, c]
    obtain ⟨hcf, hsk⟩ := rfs_fresh_of_BEv
      (p := b) (st := { st with recv := setRecvChain st.recv c', spqr := spqr' })
      hB7.2.2 hrecv' rfl hcr hck hci hN
    exact rfs_RF_append_store b _ hcf hsk hB7.1
  rcases hopk : o.opk with _ | opkPk
  · dsimp only; exact hcommit none _ hB2
  · dsimp only; rw [run_bind_snd]; unfold DY.Libsignal.PQXDH.guardTrace; rw [Traceful.run_mk]; dsimp only
    by_cases hu : (!DY.Libsignal.PQXDH.opkUsedB ((T.append (RndE 32)).append (NetE key)) b opkPk) = true
    · rw [ite_eq_left_iff.mpr fun h => absurd hu h]; dsimp only
      rw [run_logEvent_bind_snd (Ev := PQXDHEvent)]
      exact hcommit (some opkPk) _ (rfs_BInv_append_non (PQEvE (.OPKUsed b opkPk)) rfl rfl hB2)
    · rw [ite_eq_right_iff.mpr fun h => absurd h hu]; dsimp only; exact hB2.1

theorem trRecvFreshAll_snoc_bobStart (r₀ : ProtocolSetup) (ms : List Move) (b a : Participant)
    (kh : BobKeyHandles) (regIdxA : Nat) (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat)
    (spqrMsgIdx : UInt32) (shown : Nat) (h : TRRecvFreshAll r₀ ms) (hB : ∀ o,
      ((bobHandshake b a kh regIdxA mh.ek mh.ct).run (runTraceMoves r₀ ms)).1 = some o →
      ∀ (rkey : DY.Bytes),
        let s : SessionInfo := ⟨DY.Concat.concat (DY.X25519.normalizeX25519Key rkey) o.keys.rk, false, b, a⟩
        rfs_NoRecvEv (runTraceMoves r₀ ms) s ∧ rfs_NoStored (runTraceMoves r₀ ms) s) :
    TRRecvFreshAll r₀ (ms ++ [Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx shown]) := by
  rw [rfs_RF_iff, runTrace_snoc]
  have key := rfs_RF_bobStart r₀ (runTraceMoves r₀ ms) b a kh regIdxA mh pqIdx spqrMsgIdx h hB
  unfold Move.next Move.act; rw [run_bind_snd]
  split
  · rw [Traceful.run_pure]; exact key
  · exact key

end Symbolic.Swarm.CREF.TR
