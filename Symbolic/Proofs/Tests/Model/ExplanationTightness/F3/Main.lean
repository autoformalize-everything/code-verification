/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon -- proof-setup: allow-public-import
import Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.PubClosure
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# Replay-Aliasing Tightness for `HandshakeRootCompromised`

States and proves `not_handshakeRootOverExcuse` (`¬ HandshakeRootOverExcuse`) and
`oldOverExcuses_replay_witness` (`OldOverExcusesReplayWitness`) on the concrete replay trace `fTr`
extending `HonestSession.t8` with `compromiseSPK "bob"` and a replayed `bobStart`. Under the
session-scoped `HandshakeRootCompromised`, cross-handshake key-value aliasing never excuses an
unexcused session, whereas the existential baseline `HandshakeRootCompromised_old` excuses Alice's
uncompromised message-0 seed `mkA` on `fTr`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.Main

open Symbolic.Proofs.DyWP.ComposedWP (append2_ev_at at?_mono evIdxOf evIdxOf_append_ev evIdxOf_nil
  eventLoggedAt_mono eventLoggedAt_of_at? isCanonicalKey_dhPk mem_evIdxOf not_logged_of_evIdxOf
  x25519LowOrder_dhPk)
open Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.PubClosure (Pub Pub.not_agree
  Pub.not_createChain_snd Pub.not_kdfCk_snd Pub.not_pqxdhIkm Pub.not_pqxdhKdf_rk Pub.not_rand
  Pub.not_trMsgKeys_cipherKey Pub.of_attackerKnows Pub.rand Pub.spqrSendKey_of
  baseAttackerKnows_append_cEv baseAttackerKnows_append_ev baseAttackerKnows_append_net
  baseAttackerKnows_append_rnd baseAttackerKnows_append_trEv)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (cB cB' coins0 dhsA evIdx_t4_false ikA ikB
  key0 keys1 kh1 m0 mh1 o1 pqm0 pqskB recv8 seedB0 seedB0_eq spkB stA0 stB00 t1_eq t2_eq t3_eq t4
  t4_eq t4_facts t4_length t5 t5_length t6 t6_length t7 t7_length t8 t8_aliceDone_at t8_bobDone_at
  t8_length t8_reach)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (EvC EvP EvT NetE RndE Runs Runs.bind Runs.bobStart
  Runs.getKey Runs.logEvent Runs.sendMessage StP StT aliceOutOpt aliceTr aliceTrOpt aliceTrOpt_le
  bobAgreement_honest bobSt0 bobStart_reachable compromiseSPK_reachable dec_ok encMsg encSig encTr
  encTr_le encTr_msg_at encTr_pq_at evIdxOf_encTr_pq genPQPrekeyTr genSignedPrekeyTr mac_ok
  parse_encMsg ratchetState reach_of_runs recvSt registerIdentityTr rnd runs_cast skipTr_zero)
open Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon (TestTracePredicates
  mkTestTracePredicates FSQueryP)
open DY DY.Comparse DY.DiffieHellman DY.PQKem DY.Libsignal.Composed
open DY.Libsignal.TripleRatchet (SessionInfo kdfCk setRecvChain TRState TREvent spqrB2A
  DerivesChain DerivesMsgKey)
open DY.Libsignal.TripleRatchet.Cheval (HandshakeRootCompromised)
open DY.Libsignal.PQXDH
  (PQXDHEvent HandshakeKeys HandshakeKeysAt HandshakeWasCompromisedAt pqxdhKdf pqxdhIkm agree)

/-! ## Statements -/

/-- The excuse that `FSQueryP P` grants for the message-key seed `mk`. -/
@[expose] def FSExcuse (P : TestTracePredicates) (mk : Bytes) : Prop :=
  P.Compromised mk ∨ (∃ ck, DerivesMsgKey ck mk ∧ P.Compromised ck) ∨
    (∃ rk ck, DerivesChain rk ck ∧ DerivesMsgKey ck mk ∧ P.Compromised rk)

theorem fsQuery_iff (P : TestTracePredicates) :
    FSQueryP P ↔ ∀ mk, P.MessageKey mk → P.AttackerKnows mk → FSExcuse P mk := Iff.rfl

/-- Whether some reachable trace has an attacker-unknown message-key seed `mk` from an unexcused
session at `j₂` that `FSExcuse (mkTestTracePredicates tr)` excuses via aliasing with `j₁ ≠ j₂`. -/
@[expose] def HandshakeRootOverExcuse : Prop :=
  ∃ tr : ExecTrace, tr.Reachable reachability ∧
    ∃ (mk : Bytes) (keys : HandshakeKeys) (j₁ j₂ : Nat) (s : SessionInfo) (ck : Bytes),
      tr.EventLogged (ComposedEvent.HandshakeSession s j₂) ∧
      HandshakeKeysAt tr j₂ keys ∧ ¬ HandshakeWasCompromisedAt tr j₂ ∧
      (∃ dir pqSalt n i parentStateIdx, tr.EventLogged (TREvent.MessageKey s dir mk pqSalt n i parentStateIdx)) ∧
      (mkTestTracePredicates tr).MessageKey mk ∧ ¬ (mkTestTracePredicates tr).AttackerKnows mk ∧
      FSExcuse (mkTestTracePredicates tr) mk ∧
      DerivesChain keys.rk ck ∧ DerivesMsgKey ck mk ∧ HandshakeRootCompromised tr keys.rk ∧
      j₁ ≠ j₂ ∧ HandshakeKeysAt tr j₁ keys ∧ HandshakeWasCompromisedAt tr j₁

/-- Existential baseline predicate excusing `k` whenever some handshake deriving `k` is excused. -/
@[expose] def HandshakeRootCompromised_old (tr : ExecTrace) (k : Bytes) : Prop :=
  ∃ keys j, HandshakeKeysAt tr j keys ∧ HandshakeWasCompromisedAt tr j ∧ (k = keys.rk ∨ k = keys.ck)

/-- `mkTestTracePredicates tr` with `HandshakeRootCompromised_old` in place of `HandshakeRootCompromised`. -/
@[expose] def tracePredicatesOld (tr : ExecTrace) : TestTracePredicates :=
  let P := mkTestTracePredicates tr
  { P with
    Compromised := fun k =>
      (∃ s i, tr.EventLogged (TREvent.ExposedRK s k i)) ∨
      (∃ s i, tr.EventLogged (TREvent.ExposedDHs s k i)) ∨
      (∃ s ns i, tr.EventLogged (TREvent.ExposedCKs s k ns i)) ∨
      (∃ s nr i, tr.EventLogged (TREvent.ExposedCKr s k nr i)) ∨
      (∃ s n i, tr.EventLogged (TREvent.ExposedMK s k n i)) ∨
      HandshakeRootCompromised_old tr k ∨
      (P.HonestDH k ∧ tr.EventLogged PQXDHEvent.BrokenDH) }

/-- Existence of a reachable trace and attacker-unknown seed excused by `tracePredicatesOld` only. -/
@[expose] def OldOverExcusesReplayWitness : Prop :=
  ∃ tr : ExecTrace, tr.Reachable reachability ∧ ∃ mk : Bytes, (mkTestTracePredicates tr).MessageKey mk ∧
      ¬ (mkTestTracePredicates tr).AttackerKnows mk ∧
      FSExcuse (tracePredicatesOld tr) mk ∧ ¬ FSExcuse (mkTestTracePredicates tr) mk

/-! ## Replay Witness Trace `fTr` -/

private theorem t_le_t8 : t4 ≤ t8 ∧ t5 ≤ t8 ∧ t6 ≤ t8 ∧ t7 ≤ t8 := by
  have h78 : t7 ≤ t8 := by dsimp only [t8]; dy_le
  have h68 : t6 ≤ t8 := Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) h78
  have h58 : t5 ≤ t8 := Trace.le_trans _ _ _ (encTr_le _ _ _ _ _) h68
  exact ⟨Trace.le_trans _ _ _ (aliceTrOpt_le _ _ _ _ _ _ _ _) h58, h58, h68, h78⟩

private def tC : ExecTrace := (t8.append (EvP (.CompromisedSPK "bob" (dhPk spkB)))).append (NetE spkB)
private abbrev dhsR : Bytes := rnd 56 32
private def stR' : TRState := (ratchetState stB00 (dhPk dhsA) dhsR).1
private def stR1 : TRState := { stR' with recv := [cB'], spqr := recvSt (Spqr.spqrInit keys1.pqr spqrB2A) pqm0 }

private def fTr : ExecTrace :=
  let tr1 := (tC.append (RndE 32)).append (NetE key0)
  let tr5 := (((tr1.append (EvP (.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) none o1.ek o1.ct keys1))).append
      (EvT (.DHRatchet "bob" "alice" (dhPk dhsA) (dhPk dhsR)))).append
      (EvT (.HonestDH (stR'.sessionInfo "bob") dhsR 0))).append
      (EvC (.HandshakeSession (stR'.sessionInfo "bob") 58))
  ((tr5.append (EvT (.Received "bob" "alice" (dhPk dhsA) 0 m0))).append
    (EvT (.MessageKey (stR'.sessionInfo "bob") .receiver seedB0 key0 0 2 64))).append (StT "bob" stR1)

private theorem tC_length : tC.length = 56 := by dsimp only [tC]; simp only [dylean_trace_simps, t8_length]

private theorem fTr_reach : fTr.Reachable reachability := by
  have hC : tC.Reachable reachability := reach_of_runs (by
    unfold DY.Libsignal.PQXDH.compromiseSPK
    exact Runs.bind (Runs.getKey (sk := spkB) (at?_mono t_le_t8.1 t4_facts.2.2.2.2.1))
      (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _)))
    (compromiseSPK_reachable t8_reach)
  obtain ⟨ha1, _, _, hb9, hs13, _, _, hp19, _, _⟩ := t4_facts
  obtain ⟨h48, h58, h68, _⟩ := t_le_t8
  have h8C : t8 ≤ tC := by dsimp only [tC]; dy_le
  have h4C : t4 ≤ tC := Trace.le_trans _ _ _ h48 h8C
  have h5C : t5 ≤ tC := Trace.le_trans _ _ _ h58 h8C
  have h6C : t6 ≤ tC := Trace.le_trans _ _ _ h68 h8C
  have hset : setRecvChain stR'.recv cB' = [cB'] := by
    simp [setRecvChain, stR', ratchetState, cB', cB, stB00, bobSt0, DY.Libsignal.TripleRatchet.maxReceiverChains]
  refine reach_of_runs (runs_cast (Runs.bobStart (kh := kh1) (mh := mh1) (keys := keys1)
    (msg := encSig stA0 coins0 key0 m0) (t := encMsg stA0 coins0 key0 m0)
    (st' := stR') (c := cB) (c' := cB') (seed := seedB0) (pq := key0) (m := m0)
    (at?_mono h4C hb9) (at?_mono h4C hs13) (at?_mono h4C hp19) rfl (at?_mono h4C ha1)
    (at?_mono h5C (by dsimp only [t5, aliceTr, aliceTrOpt, mh1]; dy_at [t4_length]))
    (at?_mono h5C (by dsimp only [t5, aliceTr, aliceTrOpt, mh1]; dy_at [t4_length])) (isCanonicalKey_dhPk _)
    (bobAgreement_honest ikA (rnd t4.length 32) ikB spkB pqskB (rnd (t4.length + 1) 32))
    (at?_mono h6C (encTr_msg_at t5 "alice" 30 stA0 coins0 key0 m0 (by rw [t5_length]) (by rw [t5_length]) (by rw [t5_length]; rfl)))
    (parse_encMsg _ _ _ _) rfl (x25519LowOrder_dhPk dhsA) (by rw [tC_length]; rfl) rfl recv8
    (at?_mono (by dy_le) (at?_mono h6C (encTr_pq_at t5 "alice" 30 stA0 key0 key0 (by rw [t5_length]; rfl) (by rw [t5_length]))))
    (mac_ok seedB0_eq rfl rfl) (dec_ok seedB0_eq) (stOut := stR1) (by rw [hset]; rfl))
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; try simp only [dylean_trace_simps, tC_length])
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; dsimp only [fTr]; simp only [dylean_trace_simps, tC_length]; rfl))
    (bobStart_reachable hC)

private theorem t_le_fTr : t6 ≤ fTr ∧ t8 ≤ fTr ∧ tC ≤ fTr := by
  have hCf : tC ≤ fTr := by dsimp only [fTr]; dy_le
  have h8f : t8 ≤ fTr := Trace.le_trans _ _ _ (by dsimp only [tC]; dy_le) hCf
  exact ⟨Trace.le_trans _ _ _ t_le_t8.2.2.1 h8f, h8f, hCf⟩

private theorem loggedAt_unique {E : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT E)]
    {tr : ExecTrace} {e₁ e₂ : E} {i : Nat} (h₁ : tr.EventLoggedAt e₁ i) (h₂ : tr.EventLoggedAt e₂ i) : e₁ = e₂ := by
  rw [Trace.EventLoggedAt_eq_getEventAt] at h₁ h₂; exact Option.some.inj (h₁.symm.trans h₂)

private def isDoneEv : PQXDHEvent → Bool | .AliceDone .. | .BobDone .. => true | _ => false
private def isIKorDH : PQXDHEvent → Bool | .CompromisedIK .. | .BrokenDH => true | _ => false
private def isExposedEv : TREvent → Bool
  | .ExposedRK .. | .ExposedDHs .. | .ExposedCKs .. | .ExposedCKr .. | .ExposedMK .. => true | _ => false

private theorem fTr_done_idx : evIdxOf PQXDHEvent fTr isDoneEv = [27, 47, 58] := by
  dsimp only [fTr]; dy_ev_peel
  rw [evIdxOf_append_ev, show isDoneEv _ = true from rfl, Bool.cond_true]; simp only [dylean_trace_simps, tC_length]
  dy_ev_peel; dsimp only [tC]; dy_ev_peel; dsimp only [t8]; dy_ev_peel
  rw [evIdxOf_append_ev, show isDoneEv _ = true from rfl, Bool.cond_true]; simp only [dylean_trace_simps, t7_length]
  dy_ev_peel; dsimp only [t7, t6]; rw [evIdxOf_encTr_pq, evIdxOf_encTr_pq]
  dsimp only [t5, aliceTr, aliceTrOpt]; dy_ev_peel
  rw [evIdxOf_append_ev, show isDoneEv _ = true from rfl, Bool.cond_true]; simp only [dylean_trace_simps, t4_length]
  dy_ev_peel; rw [show evIdxOf PQXDHEvent t4 isDoneEv = [] from evIdx_t4_false isDoneEv (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)]; rfl

private theorem fTr_no_ikOrDH {e : PQXDHEvent} (hl : fTr.EventLogged e) (hp : isIKorDH e = true) : False :=
  not_logged_of_evIdxOf (by
    dsimp only [fTr]; dy_ev_peel; dsimp only [tC]; dy_ev_peel; dsimp only [t8]; dy_ev_peel
    dsimp only [t7, t6]; rw [evIdxOf_encTr_pq, evIdxOf_encTr_pq]; dsimp only [t5, aliceTr, aliceTrOpt]; dy_ev_peel
    exact evIdx_t4_false isIKorDH (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)) hp hl

private theorem fTr_no_exposed {e : TREvent} (hl : fTr.EventLogged e) (hp : isExposedEv e = true) : False :=
  not_logged_of_evIdxOf (by
    have henc : ∀ tr me stH st pq, evIdxOf TREvent (encTr tr me stH st pq) isExposedEv = evIdxOf TREvent tr isExposedEv :=
      fun _ _ _ _ _ => by dsimp only [encTr]; dy_ev_peel
    dsimp only [fTr]; dy_ev_peel; dsimp only [tC]; dy_ev_peel; dsimp only [t8]; dy_ev_peel
    dsimp only [t7, t6]; rw [henc, henc]; dsimp only [t5, aliceTr, aliceTrOpt]; dy_ev_peel
    rw [t4_eq]; dsimp only [genPQPrekeyTr]; dy_ev_peel; rw [t3_eq]; dsimp only [genSignedPrekeyTr]; dy_ev_peel
    rw [t2_eq]; dsimp only [registerIdentityTr]; dy_ev_peel; rw [t1_eq]; dsimp only [registerIdentityTr]; dy_ev_peel
    exact evIdxOf_nil TREvent isExposedEv) hp hl

/-! ## Secrecy of Alice's Message-0 Seed `mkA` on `fTr` -/

private abbrev SecL (t : Nat) : Prop := t ≠ 22 ∧ t ≠ 5
private def NetPub (tr : ExecTrace) : Prop := ∀ y, tr.BaseAttackerKnows y → Pub SecL y
private abbrev mkA : Bytes := (kdfCk stA0.cks).2

private theorem fTr_not_knows_mkA : ¬ (mkTestTracePredicates fTr).AttackerKnows mkA := by
  have hnil : NetPub Trace.nil := fun _ h => False.elim (by rwa [DY.Trace.BaseAttackerKnows_eq_1] at h)
  have hnet : ∀ {tr m}, NetPub tr → Pub SecL m → NetPub (tr.append (NetE m)) :=
    fun h hm y hy => (baseAttackerKnows_append_net .. |>.1 hy).elim (· ▸ hm) (h y)
  have hrnd : ∀ {tr n}, NetPub tr → NetPub (tr.append (RndE n)) := fun h y hy => h y ((baseAttackerKnows_append_rnd ..).1 hy)
  have htrE : ∀ {tr e}, NetPub tr → NetPub (tr.append (EvT e)) := fun h y hy => h y ((baseAttackerKnows_append_trEv ..).1 hy)
  have hpqE : ∀ {tr e}, NetPub tr → NetPub (tr.append (EvP e)) := fun h y hy => h y ((baseAttackerKnows_append_ev ..).1 hy)
  have hcE : ∀ {tr e}, NetPub tr → NetPub (tr.append (EvC e)) := fun h y hy => h y ((baseAttackerKnows_append_cEv ..).1 hy)
  have hstT : ∀ {tr me st}, NetPub tr → NetPub (tr.append (StT me st)) :=
    fun h y hy => h y ((Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_trSt ..).1 hy)
  have hstP : ∀ {tr me st}, NetPub tr → NetPub (tr.append (StP me st)) :=
    fun h y hy => h y ((Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_pqSt ..).1 hy)
  have hreg : ∀ {tr p}, NetPub tr → NetPub (registerIdentityTr tr p) :=
    fun h => hstP (hnet (hnet (hpqE (hrnd h)) (.dhPub _)) (.vkPub _))
  have hspk : ∀ {tr b ik}, NetPub tr → NetPub (genSignedPrekeyTr tr b ik) :=
    fun h => hnet (hnet (hstP (hpqE (hrnd (hrnd h)))) (.dhPub _)) (.sig _ _ _)
  have hpqk : ∀ {tr b ik}, NetPub tr → NetPub (genPQPrekeyTr tr b ik) :=
    fun h => hnet (hnet (hstP (hpqE (hrnd (hrnd h)))) (.kemPub _)) (.sig _ _ _)
  have henc : ∀ {tr me stH st pq}, NetPub tr → SecL tr.length → NetPub (encTr tr me stH st pq) := fun h hm =>
    hnet (hstT (htrE (htrE (hnet (hrnd (hrnd h)) (Pub.spqrSendKey_of _ _)))))
      (.cat (.trWire (.dhPub _) (.enc (.rand hm)) (.spqrSendMsg _ _)) (.trunc _))
  have h4 : NetPub t4 := by rw [t4_eq, t3_eq, t2_eq, t1_eq]; exact hpqk (hspk (hreg (hreg hnil)))
  have h5 : NetPub t5 := hstT (hcE (htrE (hpqE (hnet (hnet (hrnd (hrnd (hrnd h4))) (.dhPub _)) (.encap _ _)))))
  have h7 : NetPub t7 := henc (henc h5 (by rw [t5_length]; decide)) (by rw [t6_length]; decide)
  have h8 : NetPub t8 := hstT (htrE (htrE (hcE (htrE (htrE (hpqE (hnet (hrnd h7) (Pub.spqrSendKey_of stA0.spqr coins0))))))))
  have hC : NetPub tC := hnet (hpqE h8) (Pub.rand (n := 32) (show SecL 10 by decide))
  have hF : NetPub fTr := hstT (htrE (htrE (hcE (htrE (htrE (hpqE (hnet (hrnd hC) (Pub.spqrSendKey_of stA0.spqr coins0))))))))
  have hkeys : keys1 = pqxdhKdf (pqxdhIkm (agree (dhPk spkB) ikA) (agree (dhPk ikB) (rnd 22 32))
      (agree (dhPk spkB) (rnd 22 32)) none (kemEncap (kemPk pqskB) (rnd 23 32)).2) := by
    unfold keys1 o1 Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt
      DY.Libsignal.PQXDH.aliceAgreement
    rw [t4_length]; rfl
  have hnot_rk : ¬ Pub SecL keys1.rk := by
    rw [hkeys]
    exact Pub.not_pqxdhKdf_rk (Pub.not_pqxdhIkm (Pub.not_agree (Pub.not_rand (fun h => h.1 rfl))
      (Pub.not_rand (fun h => h.2 rfl))))
  have hnot : ¬ Pub SecL mkA := Pub.not_kdfCk_snd (Pub.not_createChain_snd (dhPk spkB) dhsA hnot_rk)
  rintro ⟨pqSalt, _, hk | hk⟩
  · exact hnot (Pub.of_attackerKnows hF hk)
  · exact Pub.not_trMsgKeys_cipherKey pqSalt hnot (Pub.of_attackerKnows hF hk)

/-! ## Headline Theorems -/

/-- Cross-handshake key-value aliasing never excuses an unexcused session on any reachable trace. -/
theorem not_handshakeRootOverExcuse : ¬ HandshakeRootOverExcuse := by
  rintro ⟨tr, _, mk, keys, j₁, j₂, s, ck, _, hhk₂, hne₂, _, _, _, _, _, _, ⟨_, hall⟩, _⟩
  exact hne₂ (hall keys j₂ hhk₂ (.inl rfl))

/-- On `fTr`, the existential baseline `tracePredicatesOld` excuses `mkA` even though `mkA` is
attacker-unknown and unexcused under `mkTestTracePredicates`. -/
theorem oldOverExcuses_replay_witness : OldOverExcusesReplayWitness := by
  have hA : fTr.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB)
      (kemPk pqskB) none o1.ek o1.ct keys1) 27 := eventLoggedAt_mono t_le_fTr.2.1 t8_aliceDone_at
  have hB : fTr.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) none o1.ek o1.ct keys1) 47 := eventLoggedAt_mono t_le_fTr.2.1 t8_bobDone_at
  have hR : fTr.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) none o1.ek o1.ct keys1) 58 := eventLoggedAt_of_at? (by dsimp only [fTr]; dy_at [tC_length])
  have hmk : (mkTestTracePredicates fTr).MessageKey mkA :=
    ⟨_, _, _, _, _, _, ⟨35, eventLoggedAt_of_at? (at?_mono t_le_fTr.1 (by dsimp only [t6, encTr]; dy_at [t5_length]))⟩⟩
  have hkeys : ∀ {j keys}, HandshakeKeysAt fTr j keys → keys = keys1 := by
    rintro j keys ⟨_, _, _, _, _, _, _, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩
    · have hm := mem_evIdxOf (p := isDoneEv) h rfl
      rw [fTr_done_idx] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · cases loggedAt_unique h hA; rfl
      · cases loggedAt_unique h hB
      · cases loggedAt_unique h hR
    · have hm := mem_evIdxOf (p := isDoneEv) h rfl
      rw [fTr_done_idx] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · cases loggedAt_unique h hA
      · cases loggedAt_unique h hB; rfl
      · cases loggedAt_unique h hR; rfl
  have hne27 : ¬ HandshakeWasCompromisedAt fTr 27 := by
    rintro (⟨_, _, _, _, _, _, _, _, _, _, _, hx⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩)
    · rcases hx with ⟨j, hj, _⟩ | ⟨j, hj, _⟩ <;> exact fTr_no_ikOrDH ⟨j, hj⟩ rfl
    · cases loggedAt_unique h hA
  have hnotC : ∀ k, ¬ (mkTestTracePredicates fTr).Compromised k := by
    rintro k (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨⟨_, _, hk, hkk⟩, hall⟩ | ⟨_, h⟩)
    · exact fTr_no_exposed h rfl
    · exact fTr_no_exposed h rfl
    · exact fTr_no_exposed h rfl
    · exact fTr_no_exposed h rfl
    · exact fTr_no_exposed h rfl
    · obtain rfl := hkeys hk
      exact hne27 (hall keys1 27 ⟨_, _, _, _, _, _, _, .inl ⟨_, _, hA⟩⟩ hkk)
    · exact fTr_no_ikOrDH h rfl
  exact ⟨fTr, fTr_reach, mkA, hmk, fTr_not_knows_mkA,
    .inr (.inr ⟨keys1.rk, stA0.cks, ⟨keys1.rk, dhPk spkB, dhsA, .refl, rfl⟩, ⟨0, rfl⟩,
      .inr (.inr (.inr (.inr (.inr (.inl ⟨keys1, 58, ⟨_, _, _, _, _, _, _, .inr ⟨_, _, hR⟩⟩,
        .inr ⟨"bob", "alice", dhPk ikB, dhPk ikA, dhPk spkB, kemPk pqskB, none, o1.ek, o1.ct, keys1, hR,
          .inl (.inr (.inl ⟨54, eventLoggedAt_mono t_le_fTr.2.2 (append2_ev_at t8 _ _ t8_length), by decide⟩))⟩,
        .inl rfl⟩)))))⟩),
    by rintro (h | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩) <;> exact hnotC _ h⟩

end Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.Main
