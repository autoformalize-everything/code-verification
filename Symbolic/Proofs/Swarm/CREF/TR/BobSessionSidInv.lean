/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.DyWP.CompStepWP -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompInv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompPresBob -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStepBobSid -- proof-setup: allow-public-import
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.Swarm.CREF.Prelude

/-!
# Provenance of Non-Initiator `HandshakeSession` Descriptors

Proves `bobSessionSidInv_of_reachable` (`BobSidLink`) and `bobStart_sid_fresh`: on any
reachable composed trace, every logged `ComposedEvent.HandshakeSession s d` with
`s.initiator = false` has a `PQXDHEvent.BobDone s.me` event logged at index `d` whose
root key is bound in `s.sid`.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP

open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.PQXDH (PQXDHEvent PQXDHState HandshakeKeys BundleHandles
  BobKeyHandles PreKeyMsgHandles opkUsedB bobAgreement serializedIk)
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg RecvChain
  SessionInfo KeyDir createChain consumeMessageKey computeMac findRecvChain
  setRecvChain recvChainFor kdfCk parseTrSignalMsg logSkippedKeys
  logMessageKeyAndStore receiveSignalMsg verifyMacAndDecrypt
  ensureReceiverChain dhRatchetStep messageEncrypt messageDecrypt
  messageDecryptSkipped traceLength spqrA2B maxReceiverChains x25519LowOrder
  trMsgKeys)
open DY.Libsignal.Composed
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE PQStE TRStE PQEvE TREvE CEvE
  TRStateStoredAt PQXDHStoredAt NetMsgAt aliceOut run_bind_fst trStateStoredAt_append_other)
open Symbolic.Swarm.COMPOSED.CompTrace.CompRun (run_logEvent_bind_snd
  run_logMessageKeyAndStore_snd)
open Symbolic.Swarm.COMPOSED.CompInv.CompPresBob (bobRatchetedSt bobRatchetedChain
  run_logSkippedKeys_bind_snd)
open Symbolic.Swarm.COMPOSED.CompKeyInversion (rnd)
open Symbolic.Proofs.Swarm.COMPOSED.CompStep (step_aliceStart step_bobStart
  step_messageEncrypt step_messageDecrypt step_messageDecryptSkipped)

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

/-! ## General Trace Stepping Helpers -/

theorem run_traceLength_bind_snd {α : Type} (g : Nat → Traceful α) (t : ExecTrace) :
    ((traceLength >>= g).run t).2.val = ((g t.length).run t).2.val :=
  Symbolic.Swarm.COMPOSED.CompTrace.CompRun.run_traceLength_bind_snd g t

theorem run_storeLocalState_tr_snd (p : Participant) (st : TRState) (t : ExecTrace) :
    ((PersistentLocalState.storeLocalState p st).run t).2.val = t.append (TRStE p st) :=
  Symbolic.Swarm.COMPOSED.CompTrace.CompRun.run_storeLocalState_snd p st t

private theorem verifyMacAndDecrypt_mac_eq {st : TRState} {msg : TRSignalMsg}
    {pqSalt seed m : DY.Bytes} {tr : ExecTrace}
    (h : ((verifyMacAndDecrypt st msg pqSalt seed).run tr).1 = some m) :
    msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire := by
  unfold verifyMacAndDecrypt at h; rw [run_bind_fst] at h
  by_cases hM : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire
  · exact hM
  · simp only [_root_.guard, hM, ↓reduceIte, Traceful.run_failure] at h; cases h

theorem bobAgreement_eq_pqxdhKdf {sB sS sQ : DY.Bytes} {o : Option DY.Bytes}
    {ikA ek ct : DY.Bytes} {keys : HandshakeKeys}
    (hbob : bobAgreement sB sS sQ o ikA ek ct = some keys) :
    keys = DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm
      (DY.Libsignal.PQXDH.agree ikA sS) (DY.Libsignal.PQXDH.agree ek sB)
      (DY.Libsignal.PQXDH.agree ek sS) (o.map (DY.Libsignal.PQXDH.agree ek ·))
      ((DY.Libsignal.PQXDH.errToOption (PQKem.kemDecap sQ ct)).getD
        (PQKem.kemRejKey sQ ct))) :=
  (Option.some.inj hbob).symm

/-- Predicate asserting that no `TRStE` entry was appended between `tr₀` and `tr₁`. -/
@[expose] def NoNewTRStore (tr₀ tr₁ : ExecTrace) : Prop :=
  ∀ p st idx, TRStateStoredAt p st idx tr₁ → TRStateStoredAt p st idx tr₀

theorem NoNewTRStore.refl (tr : ExecTrace) : NoNewTRStore tr tr := fun _ _ _ h => h

theorem NoNewTRStore.trans {tr₀ tr₁ tr₂ : ExecTrace}
    (h01 : NoNewTRStore tr₀ tr₁) (h12 : NoNewTRStore tr₁ tr₂) : NoNewTRStore tr₀ tr₂ :=
  fun p st idx h => h01 p st idx (h12 p st idx h)

theorem NoNewTRStore.append_other {tr : ExecTrace} {E : Type} [ExecTraceTypes.Has E] {e : E}
    (hst : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
        Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) = none := by rfl) :
    NoNewTRStore tr (tr.append e) :=
  fun _ _ _ h => trStateStoredAt_append_other hst h

theorem noNewTRStore_logSkippedKeys (s : SessionInfo) (pk : DY.Bytes) (rIdx src : Nat) :
    ∀ (k : Nat) (ck : DY.Bytes) (n : UInt32) (tr : ExecTrace),
      NoNewTRStore tr ((logSkippedKeys s pk rIdx src ck n k).run tr).2.val
  | 0, _, _, tr => by
    unfold logSkippedKeys
    rw [Traceful.run_pure]
    exact NoNewTRStore.refl tr
  | k + 1, ck, n, tr => by
    unfold logSkippedKeys
    rw [run_logEvent_bind_snd (Ev := TREvent)]
    exact NoNewTRStore.trans (NoNewTRStore.append_other rfl)
      (noNewTRStore_logSkippedKeys s pk rIdx src k (kdfCk ck).1 (n + 1) _)

local macro "step_le" : tactic =>
  `(tactic| repeat (first
    | assumption
    | exact Trace.le_refl _
    | exact Trace.append_le _ _
    | exact (Traceful.run _ _).2.property
    | refine Trace.le_trans _ _ _ ?_ (Trace.append_le _ _)
    | refine Trace.le_trans _ _ _ ?_ (Traceful.run _ _).2.property))

local macro "step_nns" : tactic =>
  `(tactic| repeat (first
    | assumption
    | exact NoNewTRStore.refl _
    | exact NoNewTRStore.append_other rfl
    | exact noNewTRStore_logSkippedKeys _ _ _ _ _ _ _ _
    | refine NoNewTRStore.trans ?_ (NoNewTRStore.append_other rfl)
    | refine NoNewTRStore.trans ?_ (noNewTRStore_logSkippedKeys _ _ _ _ _ _ _ _)))

local macro "non_ev" : term => `(by intros; rintro ⟨⟩)

local macro "non_skipped_ev(" Inv:term ")" : term =>
  `(∀ (t : ExecTrace) (ev : TREvent),
      (∀ s pk n seed rIdx src, ev ≠ .SkippedKeyStored s pk n seed rIdx src) →
      $Inv t → $Inv (t.append (TREvE ev)))

local macro "bob_tr4_body(" b:term ", " a:term ", " sB:term ", " sS:term ", " sQ:term ", "
    o:term ", " ikA:term ", " ek:term ", " ct:term ", " keys:term ", " msg:term ", "
    c:term ", " tr_pre:term ", " st:ident ", " tr1:ident ", " tr4:ident ", "
    skipped:ident ", " childIdx:ident ", " body:term ")" : term =>
  `(let $tr1 := ($tr_pre).append (PQEvE (.BobDone $b $a (dhPk $sB) $ikA (dhPk $sS)
      (PQKem.kemPk $sQ) (($o).map dhPk) $ek $ct $keys))
    let tr2 := ($tr1).append (TREvE (.DHRatchet $b ($st).peer ($msg).ratchetKey (dhPk ($st).dhs)))
    let tr3 := tr2.append (TREvE (.HonestDH (($st).sessionInfo $b) ($st).dhs (($st).rIdx - 2)))
    let $tr4 := tr3.append (CEvE (.HandshakeSession (($st).sessionInfo $b) ($tr_pre).length))
    let $skipped := ($msg).counter.toNat - ($c).index.toNat
    let $childIdx := ($tr4).length + $skipped + 2
    $body)

local macro "bob_common_hyps(" tr:term ", " a:term ", " spqrMsgIdx:term ", "
    sB:ident ", " sS:ident ", " ikA:ident ", " keys:ident ", " msg:ident ", "
    seed:ident ", " c':ident ", " spqr':ident ", " key:ident ", " pqSalt:ident ", "
    tr_pre:ident ", " st:ident ", " c:ident ", " rest:term ")" : term =>
  `(let dhs := rnd ($tr).length 32
    let $st := bobRatchetedSt $a (dhPk $sB) $ikA $keys $sS ($msg).ratchetKey dhs
    let $c := bobRatchetedChain $keys ($msg).ratchetKey $sS
    consumeMessageKey $c ($msg).counter = some ($seed, $c') →
    Spqr.spqrRecv ($st).spqr ($msg).pqRatchet $spqrMsgIdx = some ($spqr', $key) →
    ($msg).mac = computeMac (trMsgKeys $pqSalt $seed).macKey ($st).peerIk ($st).myIk ($msg).wire →
    $tr ≤ $tr_pre → ($tr).length < ($tr_pre).length → NoNewTRStore $tr $tr_pre → $rest)

local macro "md_common_hyps(" tr:term ", " me:term ", " stH:term ", " spqrMsgIdx:term ", "
    st0:ident ", " st:ident ", " c:ident ", " c':ident ", " raw:ident ", " msg:ident ", "
    seed:ident ", " spqr':ident ", " key:ident ", " pqSalt:ident ", " tr_t:ident ", "
    hspec:term ", " rest:term ")" : term =>
  `(TRStateStoredAt $me $st0 $stH $tr →
    ($raw).AttackerKnows $tr → parseTrSignalMsg $raw = some $msg → $hspec →
    consumeMessageKey $c ($msg).counter = some ($seed, $c') →
    Spqr.spqrRecv ($st).spqr ($msg).pqRatchet $spqrMsgIdx = some ($spqr', $key) →
    ($msg).mac = computeMac (trMsgKeys $pqSalt $seed).macKey ($st).peerIk ($st).myIk ($msg).wire →
    $tr ≤ $tr_t → ($tr).length < ($tr_t).length → NoNewTRStore $tr $tr_t → $rest)

local macro "recv_tail(" me:term ", " st:term ", " msg:term ", " c:term ", " c':term ", "
    src:term ", " seed:term ", " pqSalt:term ", " spqr':term ", " m:term ")" : term =>
  `(do
    logSkippedKeys (($st).sessionInfo $me) ($msg).ratchetKey ($c).rIdx $src
      ($c).chainKey ($c).index (($msg).counter.toNat - ($c).index.toNat)
    ProtocolEvent.logEvent (TREvent.Received $me ($st).peer ($msg).ratchetKey ($msg).counter $m)
    logMessageKeyAndStore $me (($st).sessionInfo $me) .receiver $seed $pqSalt
      ($msg).counter ($c).rIdx $src
      { $st with recv := setRecvChain ($st).recv $c', spqr := $spqr' })

theorem bind_receiveSignalMsg_at {Inv : ExecTrace → Prop} {α : Type}
    (msgH : Nat) {f : TRSignalMsg → Traceful α} (tr : ExecTrace) (hInv : Inv tr)
    (hf : ∀ (raw : DY.Bytes) (msg : TRSignalMsg),
      NetMsgAt raw msgH tr → raw.AttackerKnows tr →
      parseTrSignalMsg raw = some msg → Inv ((f msg).run tr).2.val) :
    Inv (((receiveSignalMsg msgH >>= f).run tr).2.val) :=
  Symbolic.Proofs.Swarm.COMPOSED.CompStep.bind_receiveSignalMsg_at msgH tr hInv
    fun msg raw hnet hak hparse => hf raw msg hnet hak hparse

/-! ## `aliceStart` Unwinder -/

/-- Initial `TRState` created by `aliceStart` from handshake output `hs` and DH secret `dhsA`. -/
@[expose] def aliceInitSt (b : Participant)
    (hs : DY.Libsignal.PQXDH.AliceHandshakeOut) (dhsA : DY.Bytes) : TRState :=
  { peer := b, myIk := serializedIk hs.ikA, peerIk := serializedIk hs.ikB,
    rk := (createChain hs.keys.rk hs.spk dhsA).1, dhs := dhsA,
    cks := (createChain hs.keys.rk hs.spk dhsA).2, ns := 0, pn := 0,
    sid := Concat.concat (DiffieHellman.dhPk dhsA) hs.keys.rk,
    initiator := true, rIdx := 1,
    recv := [{ ratchetKey := hs.spk, chainKey := hs.keys.ck, index := 0, rIdx := 1 }],
    spqr := Spqr.spqrInit hs.keys.pqr spqrA2B }

theorem preserves_aliceStart_at {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles)
    (hInv : Inv tr) (habort : Inv (tr.append (RndE 32)))
    (hbody : ∀ (ikA ikB vkB spk pqpk : DY.Bytes) (opk : Option DY.Bytes) (honest : Bool),
      PQXDHStoredAt tr a { kind := .identity, sk := ikA } idStateIdx →
      tr.EventLoggedAt (PQXDHEvent.IdentityRegistered b ikB vkB honest) regIdxB →
      NetMsgAt spk bh.spk tr → NetMsgAt pqpk bh.pqpk tr →
      let hs := aliceOut tr ikA ikB spk pqpk opk
      let tr1 := tr.append (RndE 32)
      let tr2 := tr1.append (RndE 32)
      let dhsA := rnd tr2.length 32
      let stA := aliceInitSt b hs dhsA
      let tr3 := tr2.append (RndE 32)
      let tr4 := tr3.append (NetE hs.ek)
      let tr5 := tr4.append (NetE hs.ct)
      let tr6 := tr5.append (PQEvE (.AliceDone a b hs.ikA hs.ikB hs.spk
        hs.pqpk hs.opk hs.ek hs.ct hs.keys))
      let tr7 := tr6.append (TREvE (.InitSession a b (dhPk dhsA) hs.spk))
      let tr8 := tr7.append (CEvE (.HandshakeSession (stA.sessionInfo a) tr5.length))
      tr6 ≤ tr8 → tr ≤ tr8 → NoNewTRStore tr tr8 →
      Inv (tr8.append (TRStE a stA))) :
    Inv ((aliceStart a b idStateIdx regIdxB bh).run tr).2.val :=
  step_aliceStart a b idStateIdx regIdxB bh hInv habort
    fun ikA ikB vkB spk _ pqpk _ opk honest hstA hregB hspk _ hpq _ _ _ _ _ _ =>
      hbody ikA ikB vkB spk pqpk opk honest hstA hregB hspk hpq
        (by step_le) (by step_le) (by step_nns)

/-! ## `bobStart` Unwinders -/

/-- Unwinds `bobStart` up to the `(logSkippedKeys; Received; logMessageKeyAndStore)` tail,
handling both `o = none` and `o = some oSk` uniformly. -/
theorem preserves_bobStart_tail_at {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32)
    (hInv : Inv tr) (hrnd : Inv tr → Inv (tr.append (RndE 32)))
    (hnet : ∀ (st : TRState) (msg : TRSignalMsg) (spqr' key : DY.Bytes),
      Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) →
      Inv (tr.append (RndE 32)) → Inv ((tr.append (RndE 32)).append (NetE key)))
    (hopk : ∀ (tr2 : ExecTrace) (oSk : DY.Bytes),
      Inv tr2 → Inv (tr2.append (PQEvE (.OPKUsed b (dhPk oSk)))))
    (htail : ∀ (sB sS sQ : DY.Bytes) (o : Option DY.Bytes) (ikA ek ct : DY.Bytes)
      (keys : HandshakeKeys) (raw : DY.Bytes) (msg : TRSignalMsg)
      (seed : DY.Bytes) (c' : RecvChain) (spqr' key pqSalt m : DY.Bytes)
      (tr_pre : ExecTrace),
      PQXDHStoredAt tr b { kind := .identity, sk := sB } kh.ik →
      PQXDHStoredAt tr b { kind := .signedPrekey, sk := sS } kh.spk →
      (∃ vkA honA, tr.EventLoggedAt (PQXDHEvent.IdentityRegistered a ikA vkA honA) regIdxA) →
      bobAgreement sB sS sQ o ikA ek ct = some keys →
      raw.AttackerKnows tr → parseTrSignalMsg raw = some msg →
      bob_common_hyps(tr, a, spqrMsgIdx, sB, sS, ikA, keys, msg, seed, c', spqr', key,
        pqSalt, tr_pre, st, c,
        Inv tr_pre →
        bob_tr4_body(b, a, sB, sS, sQ, o, ikA, ek, ct, keys, msg, c, tr_pre,
          st, tr1, tr4, skipped, childIdx,
          Inv ((recv_tail(b, st, msg, c, c', childIdx, seed, pqSalt, spqr', m).run tr4).2.val)))) :
    Inv ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr).2.val :=
  step_bobStart b a kh regIdxA mh pqIdx spqrMsgIdx hInv (hrnd hInv)
    (fun st msg spqr' key hspqr => hnet st msg spqr' key hspqr (hrnd hInv))
    (fun st msg spqr' key o hspqr _ => hopk _ o (hnet st msg spqr' key hspqr (hrnd hInv)))
    fun sB sS sQ o ikA vkA ek ct honA keys msg raw seed c' spqr' key pqSalt m tr_pre
      hikB hspk _ _ hregA _ _ _ hbob _ hraw_ak hparse _ hCons hSpqr _ _ hm hle34 hInv_pre hopk => by
    have hlt3 : tr.length < ((tr.append (RndE 32)).append (NetE key)).length := by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
    have hnn : NoNewTRStore tr tr_pre := by
      rcases hopk with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> step_nns
    exact htail sB sS sQ o ikA ek ct keys raw msg seed c' spqr' key pqSalt m tr_pre
      hikB hspk ⟨vkA, honA, hregA⟩ hbob hraw_ak hparse hCons hSpqr
      (verifyMacAndDecrypt_mac_eq hm) (Trace.le_trans _ _ _ (by step_le) hle34)
      (Nat.lt_of_lt_of_le hlt3 (Trace.length_le _ _ hle34)) hnn hInv_pre

/-- Full `bobStart` unwinder stepping all the way through `logSkippedKeys`, `Received`,
`MessageKey`, and `storeLocalState`. -/
theorem preserves_bobStart_at {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32)
    (hInv : Inv tr) (hrnd : Inv tr → Inv (tr.append (RndE 32)))
    (hnet : ∀ (st : TRState) (msg : TRSignalMsg) (spqr' key : DY.Bytes),
      Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) →
      Inv (tr.append (RndE 32)) → Inv ((tr.append (RndE 32)).append (NetE key)))
    (hpqEv : ∀ (t : ExecTrace) (ev : PQXDHEvent), Inv t → Inv (t.append (PQEvE ev)))
    (htrEv : non_skipped_ev(Inv))
    (hcEv : ∀ (t : ExecTrace) (ev : ComposedEvent), Inv t → Inv (t.append (CEvE ev)))
    (hbody : ∀ (sB sS sQ : DY.Bytes) (o : Option DY.Bytes) (ikA ek ct : DY.Bytes)
      (keys : HandshakeKeys) (raw : DY.Bytes) (msg : TRSignalMsg)
      (seed : DY.Bytes) (c' : RecvChain) (spqr' key pqSalt m : DY.Bytes)
      (tr_pre : ExecTrace),
      PQXDHStoredAt tr b { kind := .signedPrekey, sk := sS } kh.spk →
      bobAgreement sB sS sQ o ikA ek ct = some keys →
      raw.AttackerKnows tr → parseTrSignalMsg raw = some msg →
      bob_common_hyps(tr, a, spqrMsgIdx, sB, sS, ikA, keys, msg, seed, c', spqr', key,
        pqSalt, tr_pre, st, c,
        bob_tr4_body(b, a, sB, sS, sQ, o, ikA, ek, ct, keys, msg, c, tr_pre,
          st, tr1, tr4, skipped, childIdx,
          let skipAct := logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx childIdx
            c.chainKey c.index skipped
          let tr5 := (skipAct.run tr4).2.val
          let tr6 := tr5.append (TREvE (.Received b st.peer msg.ratchetKey msg.counter m))
          let tr7 := tr6.append (TREvE (.MessageKey (st.sessionInfo b) .receiver seed pqSalt
            msg.counter c.rIdx childIdx))
          let stFinal : TRState := { st with recv := setRecvChain st.recv c', spqr := spqr' }
          tr1 ≤ tr4 → tr ≤ tr4 → tr4 ≤ tr7 → NoNewTRStore tr tr7 → Inv tr4 →
          Inv tr5 ∧ (Inv tr7 → Inv (tr7.append (TRStE b stFinal)))))) :
    Inv ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr).2.val := by
  refine preserves_bobStart_tail_at b a kh regIdxA mh pqIdx spqrMsgIdx hInv hrnd hnet
    (fun t _ h => hpqEv t _ h) fun sB sS sQ o ikA ek ct keys raw msg seed c'
      spqr' key pqSalt m tr_pre _ hspk _ hbob hraw_ak hparse hCons hSpqr hmac
      hle_pre hlt_pre hnns_pre hInv_pre => ?_
  dsimp only
  obtain ⟨hInv5, hStore⟩ := hbody sB sS sQ o ikA ek ct keys raw msg seed c'
    spqr' key pqSalt m tr_pre hspk hbob hraw_ak hparse hCons hSpqr hmac
    hle_pre hlt_pre hnns_pre (by step_le) (by step_le) (by step_le) (by step_nns)
    (hcEv _ _ (htrEv _ _ non_ev (htrEv _ _ non_ev (hpqEv _ _ hInv_pre))))
  rw [run_logSkippedKeys_bind_snd, run_logEvent_bind_snd, run_logMessageKeyAndStore_snd]
  exact hStore (htrEv _ _ non_ev (htrEv _ _ non_ev hInv5))

/-! ## `messageEncrypt`, `messageDecryptSkipped`, and `messageDecrypt` Unwinders -/

theorem preserves_messageEncrypt_at {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (me : Participant) (stH coinsLen pqIdx : Nat) (hInv : Inv tr)
    (hrnd : ∀ t n, Inv t → Inv (t.append (RndE n)))
    (hnetKey : ∀ (st : TRState) (coins : DY.Bytes) (t : ExecTrace),
      Inv t → Inv (t.append (NetE (Spqr.spqrSend st.spqr coins).2.1)))
    (htrEv : non_skipped_ev(Inv))
    (hbody : ∀ (st : TRState) (pqSalt : DY.Bytes),
      TRStateStoredAt me st stH tr →
      let m := rnd tr.length 32
      let tr1 := tr.append (RndE 32)
      let coins := rnd tr1.length coinsLen
      let tr2 := tr1.append (RndE coinsLen)
      let spqr' := (Spqr.spqrSend st.spqr coins).1
      let key := (Spqr.spqrSend st.spqr coins).2.1
      let pqMsg := (Spqr.spqrSend st.spqr coins).2.2
      let tr3 := tr2.append (NetE key)
      let ck' := (kdfCk st.cks).1
      let seed := (kdfCk st.cks).2
      pqSalt.AttackerKnows tr3 →
      let tr4 := tr3.append (TREvE (.Sent me st.peer (dhPk st.dhs) st.ns m))
      let tr5 := tr4.append (TREvE (.MessageKey (st.sessionInfo me) .sender seed
        pqSalt st.ns st.rIdx stH))
      let st' : TRState := { st with cks := ck', ns := st.ns + 1, spqr := spqr' }
      let tr6 := tr5.append (TRStE me st')
      let mk := DY.Libsignal.TripleRatchet.trMsgKeys pqSalt seed
      let wire := DY.Libsignal.TripleRatchet.trHonestWireMsg (dhPk st.dhs) st.ns st.pn
        (SymEnc.symEnc mk.cipherKey mk.iv m) pqMsg
      let mac := computeMac mk.macKey st.myIk st.peerIk wire
      tr ≤ tr3 → tr3 ≤ tr5 → Inv tr5 → Inv (tr6.append (NetE (Concat.concat wire mac)))) :
    Inv ((messageEncrypt me stH coinsLen pqIdx).run tr).2.val :=
  step_messageEncrypt me stH coinsLen pqIdx hInv
    (fun st _ _ => hnetKey st _ _ (hrnd _ coinsLen (hrnd tr 32 hInv)))
    fun st pqSalt hst _ _ hpq_ak =>
      hbody st pqSalt hst hpq_ak (by step_le) (by step_le)
        (htrEv _ (.MessageKey _ _ _ _ _ _ _) non_ev
          (htrEv _ (.Sent _ _ _ _ _) non_ev (hnetKey st _ _ (hrnd _ coinsLen (hrnd tr 32 hInv)))))

theorem preserves_messageDecryptSkipped_at {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (me : Participant) (stH msgH evH pqIdx : Nat) (spqrMsgIdx : UInt32) (hInv : Inv tr)
    (hnetKey : ∀ (st : TRState) (msg : TRSignalMsg) (spqr' key : DY.Bytes),
      Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) →
      Inv tr → Inv (tr.append (NetE key)))
    (htrEv : non_skipped_ev(Inv))
    (hbody : ∀ (st : TRState) (raw : DY.Bytes) (msg : TRSignalMsg)
      (s : SessionInfo) (pk : DY.Bytes) (n : UInt32) (seed : DY.Bytes)
      (rIdx : Nat) (spqr' key pqSalt m : DY.Bytes),
      TRStateStoredAt me st stH tr →
      raw.AttackerKnows tr → parseTrSignalMsg raw = some msg →
      Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) →
      let tr1 := tr.append (NetE key)
      let tr2 := tr1.append (TREvE (.SkippedKeyUsed s evH))
      let tr3 := tr2.append (TREvE (.Received me st.peer pk n m))
      let tr4 := tr3.append (TREvE (.MessageKey s .receiver seed pqSalt n rIdx stH))
      tr ≤ tr4 → Inv tr4 → Inv (tr4.append (TRStE me { st with spqr := spqr' }))) :
    Inv ((messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx).run tr).2.val :=
  step_messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx hInv
    (fun st msg spqr' key hSpqr => hnetKey st msg spqr' key hSpqr hInv)
    fun st msg raw s pk n seed rIdx _ spqr' key pqSalt m hst _ hraw_ak hparse _ _ _ _ _
      hSpqr _ _ _ =>
      hbody st raw msg s pk n seed rIdx spqr' key pqSalt m hst hraw_ak hparse hSpqr
        (by step_le) (htrEv _ (.MessageKey _ _ _ _ _ _ _) non_ev
          (htrEv _ (.Received _ _ _ _ _) non_ev
            (htrEv _ (.SkippedKeyUsed _ _) non_ev (hnetKey st msg spqr' key hSpqr hInv))))

/-- Receive chain created by `dhRatchetStep st0 pk`. -/
abbrev dhRatchetNextChain (st0 : TRState) (pk : DY.Bytes) : RecvChain :=
  { ratchetKey := pk, chainKey := (createChain st0.rk pk st0.dhs).2,
    index := 0, rIdx := st0.rIdx + 2 }

/-- Ratcheted state created by `dhRatchetStep st0 pk` with fresh DH secret `dhs'`. -/
abbrev dhRatchetNextSt (st0 : TRState) (pk dhs' : DY.Bytes) : TRState :=
  let rk1 := (createChain st0.rk pk st0.dhs).1
  let c2 := createChain rk1 pk dhs'
  { st0 with
    rk := c2.1, dhs := dhs', cks := c2.2, ns := 0,
    pn := if st0.ns = 0 then 0 else st0.ns - 1, rIdx := st0.rIdx + 2,
    recv := (st0.recv ++ [dhRatchetNextChain st0 pk]).drop
      ((st0.recv.length + 1) - maxReceiverChains) }

/-- Unwinds `messageDecrypt` across both existing-chain and `dhRatchetStep` branches
up to the unified `(logSkippedKeys; Received; logMessageKeyAndStore)` tail. -/
theorem preserves_messageDecrypt_tail_at {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (me : Participant) (stH msgH pqIdx : Nat) (spqrMsgIdx : UInt32) (hInv : Inv tr)
    (hrnd : Inv tr → Inv (tr.append (RndE 32)))
    (hnetKey : ∀ (t : ExecTrace) (st : TRState) (msg : TRSignalMsg) (spqr' key : DY.Bytes),
      Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) →
      Inv t → Inv (t.append (NetE key)))
    (htrEv : ∀ (t : ExecTrace) (ev : TREvent),
      (∀ s pk n seed rIdx src, ev ≠ .SkippedKeyStored s pk n seed rIdx src) →
      (∀ s d sd pq n r p, ev ≠ .MessageKey s d sd pq n r p) →
      (∀ p q pk n m, ev ≠ .Received p q pk n m) →
      Inv t → Inv (t.append (TREvE ev)))
    (htail : ∀ (st0 st : TRState) (c c' : RecvChain) (raw : DY.Bytes)
      (msg : TRSignalMsg) (seed spqr' key pqSalt m : DY.Bytes)
      (didRatchet : Bool) (tr_t : ExecTrace),
      md_common_hyps(tr, me, stH, spqrMsgIdx, st0, st, c, c', raw, msg, seed, spqr', key,
        pqSalt, tr_t,
        (didRatchet = false ∧ st = st0 ∧ findRecvChain st0.recv msg.ratchetKey = some c ∨
         didRatchet = true ∧ st = dhRatchetNextSt st0 msg.ratchetKey (rnd tr.length 32) ∧
           c = dhRatchetNextChain st0 msg.ratchetKey ∧
           recvChainFor st0.toDRState msg.ratchetKey = some (c, true)),
        Inv tr_t →
        Inv ((recv_tail(me, st, msg, c, c', stH, seed, pqSalt, spqr', m).run tr_t).2.val))) :
    Inv ((messageDecrypt me stH msgH pqIdx spqrMsgIdx).run tr).2.val :=
  step_messageDecrypt me stH msgH pqIdx spqrMsgIdx hInv (hrnd hInv)
    (fun t st msg spqr' key ht hSpqr => by
      rcases ht with rfl | rfl
      · exact hnetKey t st msg spqr' key hSpqr hInv
      · exact hnetKey _ st msg spqr' key hSpqr (hrnd hInv))
    (fun st0 msg raw c c' seed spqr' key pqSalt m hst0 _ hraw_ak hparse hfind hCons hSpqr
      _ _ hm =>
      htail st0 st0 c c' raw msg seed spqr' key pqSalt m false _ hst0 hraw_ak hparse
        (.inl ⟨rfl, rfl, hfind⟩) hCons hSpqr (verifyMacAndDecrypt_mac_eq hm) (by step_le)
        (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]) (by step_nns)
        (hnetKey _ st0 msg spqr' key hSpqr hInv))
    (fun st0 msg raw c' seed spqr' key pqSalt m hst0 _ hraw_ak hparse hfind hlo hCons hSpqr
      _ _ hm =>
      htail st0 _ _ c' raw msg seed spqr' key pqSalt m true _ hst0 hraw_ak hparse
        (.inr ⟨rfl, rfl, rfl, by simp [recvChainFor, hfind, hlo]⟩) hCons hSpqr
        (verifyMacAndDecrypt_mac_eq hm) (by step_le)
        (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega) (by step_nns)
        (htrEv _ (.HonestDH _ _ _) non_ev non_ev non_ev
          (htrEv _ (.DHRatchet _ _ _ _) non_ev non_ev non_ev
            (hnetKey _ _ msg spqr' key hSpqr (hrnd hInv)))))

/-- Parametric preservation lemma for `logSkippedKeys` under any chain-key invariant `P`. -/
theorem logSkippedKeys_preserves {Inv : ExecTrace → Prop} {P : ExecTrace → DY.Bytes → Prop}
    (hmono : ∀ {t t' ck}, t ≤ t' → P t ck → P t' ck)
    (hstep : ∀ {t ck}, P t ck → P t (kdfCk ck).1)
    (hev : ∀ {t s pk n rIdx src ck}, P t ck → Inv t →
      Inv (t.append (TREvE (.SkippedKeyStored s pk n (kdfCk ck).2 rIdx src))))
    (s : SessionInfo) (pk : DY.Bytes) (rIdx src : Nat)
    (k : Nat) (ck : DY.Bytes) (n : UInt32) (tr : ExecTrace) (hP : P tr ck) (hInv : Inv tr) :
    Inv ((logSkippedKeys s pk rIdx src ck n k).run tr).2.val := by
  induction k generalizing ck n tr with
  | zero =>
    unfold logSkippedKeys
    rw [Traceful.run_pure]
    exact hInv
  | succ k ih =>
    unfold logSkippedKeys
    rw [run_logEvent_bind_snd (Ev := TREvent)]
    exact ih (kdfCk ck).1 (n + 1) _ (hstep (hmono (Trace.append_le tr _) hP)) (hev hP hInv)

/-- Full `messageDecrypt` unwinder stepping through `logSkippedKeys`, `Received`, `MessageKey`,
and `storeLocalState`. -/
theorem preserves_messageDecrypt_at {Inv : ExecTrace → Prop} {tr : ExecTrace}
    (me : Participant) (stH msgH pqIdx : Nat) (spqrMsgIdx : UInt32) (hInv : Inv tr)
    (hrnd : Inv tr → Inv (tr.append (RndE 32)))
    (hnetKey : ∀ (t : ExecTrace) (st : TRState) (msg : TRSignalMsg) (spqr' key : DY.Bytes),
      Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) →
      Inv t → Inv (t.append (NetE key)))
    (htrEv : non_skipped_ev(Inv))
    (hbody : ∀ (st0 st : TRState) (c c' : RecvChain) (raw : DY.Bytes)
      (msg : TRSignalMsg) (seed spqr' key pqSalt m : DY.Bytes)
      (didRatchet : Bool) (tr_t : ExecTrace),
      md_common_hyps(tr, me, stH, spqrMsgIdx, st0, st, c, c', raw, msg, seed, spqr', key,
        pqSalt, tr_t,
        (didRatchet = false ∧ st = st0 ∧ findRecvChain st0.recv msg.ratchetKey = some c ∨
         didRatchet = true ∧ st = dhRatchetNextSt st0 msg.ratchetKey (rnd tr.length 32) ∧
           c = dhRatchetNextChain st0 msg.ratchetKey),
        let skipAct := logSkippedKeys (st.sessionInfo me) msg.ratchetKey c.rIdx stH
          c.chainKey c.index (msg.counter.toNat - c.index.toNat)
        let tr5 := (skipAct.run tr_t).2.val
        let tr6 := tr5.append (TREvE (.Received me st.peer msg.ratchetKey msg.counter m))
        let tr7 := tr6.append (TREvE (.MessageKey (st.sessionInfo me) .receiver seed pqSalt
          msg.counter c.rIdx stH))
        let stFinal : TRState := { st with recv := setRecvChain st.recv c', spqr := spqr' }
        tr_t ≤ tr7 → NoNewTRStore tr tr7 → Inv tr_t →
        Inv tr5 ∧ (Inv tr7 → Inv (tr7.append (TRStE me stFinal))))) :
    Inv ((messageDecrypt me stH msgH pqIdx spqrMsgIdx).run tr).2.val := by
  refine preserves_messageDecrypt_tail_at me stH msgH pqIdx spqrMsgIdx hInv hrnd hnetKey
    (fun t ev h1 _ _ h => htrEv t ev h1 h)
    fun st0 st c c' raw msg seed spqr' key pqSalt m didRatchet tr_t
      hst0 hraw_ak hparse hspec hCons hSpqr hmac hle hlt hnns hInv_t => ?_
  obtain ⟨hInv5, hStore⟩ := hbody st0 st c c' raw msg seed spqr' key pqSalt m didRatchet tr_t
    hst0 hraw_ak hparse (hspec.imp id fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩) hCons hSpqr hmac
    hle hlt hnns (by step_le) (by step_nns) hInv_t
  rw [run_logSkippedKeys_bind_snd, run_logEvent_bind_snd (Ev := TREvent),
    run_logMessageKeyAndStore_snd]
  exact hStore (htrEv _ (.MessageKey _ _ _ _ _ _ _) non_ev
    (htrEv _ (.Received _ _ _ _ _) non_ev hInv5))

end Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP

namespace Symbolic.Swarm.CREF.TR

open DY.DiffieHellman (dhPk)
open DY.Libsignal.PQXDH (BobKeyHandles bobHandshake PQXDHEvent HandshakeKeys)
open DY.Libsignal.TripleRatchet (SessionInfo TREvent TRState)
open DY.Libsignal.Composed (ComposedEvent)
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE PQEvE PQStE TREvE TRStE CEvE
  eventLoggedAt_mono eventLoggedAt_here eventLogged_append_other_iff eventLogged_append_same_iff)
open Symbolic.Swarm.COMPOSED.CompInv.CompPresBob (bobRatchetedSt)
open Symbolic.Swarm.COMPOSED.CompPresTRExp (run_logEvent_bind_snd run_logMessageKeyAndStore_snd)
open Symbolic.Proofs.DyWP.CompStepWP (reachability_of_steps preserves_messageEncrypt
  preserves_messageDecrypt preserves_messageDecryptSkipped)
open Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP (preserves_aliceStart_at preserves_bobStart_tail_at
  logSkippedKeys_preserves)

cref_open

/-- Every non-initiator `HandshakeSession s d` has a `BobDone s.me` event logged at `d` whose root
key is bound in `s.sid`. -/
@[expose] def BobSessionSidInv (tr : ExecTrace) : Prop := BobSidLink tr

private theorem bss_witness_mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {s : SessionInfo} {d : Nat}
    (h : ∃ (pk : DY.Bytes) (a : Participant) (ikB ikA spk pqpk ek ct : DY.Bytes)
      (opk : Option DY.Bytes) (keys : HandshakeKeys),
      tr.EventLoggedAt (PQXDHEvent.BobDone s.me a ikB ikA spk pqpk opk ek ct keys) d ∧
      s.sid = DY.Concat.concat (DY.X25519.normalizeX25519Key pk) keys.rk) :
    ∃ (pk : DY.Bytes) (a : Participant) (ikB ikA spk pqpk ek ct : DY.Bytes)
      (opk : Option DY.Bytes) (keys : HandshakeKeys),
      tr'.EventLoggedAt (PQXDHEvent.BobDone s.me a ikB ikA spk pqpk opk ek ct keys) d ∧
      s.sid = DY.Concat.concat (DY.X25519.normalizeX25519Key pk) keys.rk := by
  obtain ⟨pk, a, ikB, ikA, spk, pqpk, ek, ct, opk, keys, hev, hsid⟩ := h
  exact ⟨pk, a, ikB, ikA, spk, pqpk, ek, ct, opk, keys, eventLoggedAt_mono hle hev, hsid⟩

private theorem bss_append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (ProtocolEvent.ExecEntryT ComposedEvent)) = none)
    (h : BobSessionSidInv tr) : BobSessionSidInv (tr.append e) := fun s d hl hinit =>
  bss_witness_mono (DY.Trace.append_le tr e)
    (h s d ((eventLogged_append_other_iff hnone).mp hl) hinit)

private theorem bss_append_hs {tr : ExecTrace} {s : SessionInfo} {d : Nat}
    (h : BobSessionSidInv tr)
    (hnew : s.initiator = false →
      ∃ (pk : DY.Bytes) (a : Participant) (ikB ikA spk pqpk ek ct : DY.Bytes)
        (opk : Option DY.Bytes) (keys : HandshakeKeys),
        tr.EventLoggedAt (PQXDHEvent.BobDone s.me a ikB ikA spk pqpk opk ek ct keys) d ∧
        s.sid = DY.Concat.concat (DY.X25519.normalizeX25519Key pk) keys.rk) :
    BobSessionSidInv (tr.append (CEvE (.HandshakeSession s d))) := by
  intro s' d' hl hinit
  rcases eventLogged_append_same_iff.mp hl with hl | heq
  · exact bss_witness_mono (DY.Trace.append_le tr _) (h s' d' hl hinit)
  · cases heq
    exact bss_witness_mono (DY.Trace.append_le tr _) (hnew hinit)

theorem bobSessionSidInv_of_reachable {tr : ExecTrace}
    (h : tr.Reachable DY.Libsignal.Composed.reachability) : BobSessionSidInv tr := by
  have hO : ∀ {E : Type} [ExecTraceTypes.Has E] {t : ExecTrace} {e : E},
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (ProtocolEvent.ExecEntryT ComposedEvent)) = none →
      BobSessionSidInv t → BobSessionSidInv (t.append e) :=
    fun hnone hI => bss_append_other hnone hI
  refine reachability_of_steps BobSessionSidInv
    (fun _ _ ⟨_, hev⟩ _ => by
      simp only [DY.Trace.EventLoggedAt_eq_1, DY.Trace.at?,
        DY.Trace.nil_length_not_lt, ↓reduceDIte, reduceCtorEq] at hev)
    (fun _ _ => hO rfl) (fun _ _ => hO rfl) (fun _ _ => hO rfl) (fun _ _ _ => hO rfl)
    (fun _ _ _ _ => hO rfl) ?_ ?_
    (fun me stH c pq t _ _ => preserves_messageEncrypt
      (fun _ _ => hO rfl) (fun _ _ => hO rfl) (fun _ _ => hO rfl) (fun _ _ _ => hO rfl)
      me stH c pq t)
    (fun me stH msgH pq sp t _ _ => preserves_messageDecrypt
      (fun _ _ => hO rfl) (fun _ _ => hO rfl) (fun _ _ => hO rfl) (fun _ _ _ => hO rfl)
      me stH msgH pq sp t)
    (fun me stH msgH evH pq sp t _ _ => preserves_messageDecryptSkipped
      (fun _ _ => hO rfl) (fun _ _ => hO rfl) (fun _ _ _ => hO rfl)
      me stH msgH evH pq sp t)
    h
  · intro a b idH regB bh t _ hI
    refine preserves_aliceStart_at a b idH regB bh hI (hO rfl hI)
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
    exact hO rfl (bss_append_hs
      (hO rfl (hO rfl (hO rfl (hO rfl (hO rfl (hO rfl (hO rfl hI)))))))
      fun hfalse => by
        dsimp only [Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP.aliceInitSt,
          DY.Libsignal.TripleRatchet.DRState.sessionInfo] at hfalse
        cases hfalse)
  · intro b a kh regA mh pqIdx spqrIdx t _ hI
    refine preserves_bobStart_tail_at b a kh regA mh pqIdx spqrIdx hI (hO rfl)
      (fun _ _ _ _ _ => hO rfl) (fun _ _ => hO rfl)
      fun sB sS sQ o ikA ek ct keys _ msg _ _ _ _ _ _ tr_pre
        _ _ _ _ _ _ _ _ _ _ _ _ hI_pre => ?_
    dsimp only
    let tr1 := tr_pre.append (PQEvE (.BobDone b a (dhPk sB) ikA (dhPk sS)
      (PQKem.kemPk sQ) (o.map dhPk) ek ct keys))
    let dhs := Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd t.length 32
    let st := bobRatchetedSt a (dhPk sB) ikA keys sS msg.ratchetKey dhs
    let tr2 := tr1.append (TREvE (.DHRatchet b st.peer msg.ratchetKey (dhPk st.dhs)))
    let tr3 := tr2.append (TREvE (.HonestDH (st.sessionInfo b) st.dhs (st.rIdx - 2)))
    have hbd1 : tr1.EventLoggedAt (PQXDHEvent.BobDone b a (dhPk sB) ikA (dhPk sS)
        (PQKem.kemPk sQ) (o.map dhPk) ek ct keys) tr_pre.length :=
      eventLoggedAt_here tr_pre _
    have hbd3 : tr3.EventLoggedAt (PQXDHEvent.BobDone b a (dhPk sB) ikA (dhPk sS)
        (PQKem.kemPk sQ) (o.map dhPk) ek ct keys) tr_pre.length :=
      eventLoggedAt_mono (DY.Trace.le_trans _ _ _ (DY.Trace.append_le tr1 _)
        (DY.Trace.append_le tr2 _)) hbd1
    have hI4 : BobSessionSidInv (tr3.append (CEvE (.HandshakeSession (st.sessionInfo b) tr_pre.length))) :=
      bss_append_hs (hO rfl (hO rfl (hO rfl hI_pre)))
        fun _ => ⟨msg.ratchetKey, a, dhPk sB, ikA, dhPk sS, PQKem.kemPk sQ, ek, ct,
          o.map dhPk, keys, hbd3, rfl⟩
    rw [Symbolic.Swarm.COMPOSED.CompInv.CompPresBob.run_logSkippedKeys_bind_snd,
      run_logEvent_bind_snd, run_logMessageKeyAndStore_snd]
    exact hO rfl (hO rfl (hO rfl
      (logSkippedKeys_preserves (P := fun _ _ => True) (fun _ _ => trivial) (fun _ => trivial)
        (fun _ => hO rfl) _ _ _ _ _ _ _ _ trivial hI4)))

theorem bobSidLink_of_reachable {tr : ExecTrace}
    (h : tr.Reachable DY.Libsignal.Composed.reachability) : BobSidLink tr :=
  bobSessionSidInv_of_reachable h

/-- On a reachable pre-step trace with a fresh base key `o.ek`, `bobStart`'s session descriptor has
no logged receiver key, no skipped key, and no stored local state. -/
theorem bobStart_sid_fresh {T : ExecTrace} (hreach : T.Reachable DY.Libsignal.Composed.reachability)
    {b a : Participant} {kh : BobKeyHandles} {regIdxA ekIdx ctIdx : Nat}
    {o : DY.Libsignal.PQXDH.BobHandshakeOut}
    (ho : ((bobHandshake b a kh regIdxA ekIdx ctIdx).run T).1 = some o)
    (hek : o.ek ∉ DY.Libsignal.Composed.Refinement.bobDoneBaseKeys T) (rkey : DY.Bytes) :
    let s : SessionInfo := ⟨DY.Concat.concat (DY.X25519.normalizeX25519Key rkey) o.keys.rk, false, b, a⟩
    ((∀ seed pqSalt n r pIdx i, ¬ T.EventLoggedAt (TREvent.MessageKey s .receiver seed pqSalt n r pIdx) i) ∧
      (∀ pk n seed r srcIdx i, ¬ T.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed r srcIdx) i)) ∧
    (∀ q j st, ((PersistentLocalState.getLocalState q j : Traceful TRState).run T).1 = some st →
      st.sessionInfo q ≠ s) :=
  bobStart_sid_fresh_of_link hreach (bobSidLink_of_reachable hreach) ho hek rkey

end Symbolic.Swarm.CREF.TR
