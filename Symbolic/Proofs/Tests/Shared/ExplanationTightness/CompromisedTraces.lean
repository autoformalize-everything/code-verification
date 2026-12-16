/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon -- proof-setup: allow-public-import
import Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas
import Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRPCSTraces
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Shared.ExplanationTightness.CompromisedTraces

open Symbolic.Proofs.DyWP.ComposedWP (NonDonePQX PQXDHEntry Preserves PreservesWith at?_append_at
  at?_mono bytesToLiteral_spqrSendMsg evIdxOf evIdxOf_append_ev evIdxOf_append_ev_false
  evIdxOf_nil eventLoggedAt_mono eventLoggedAt_of_at? getLocalState_tr_fst getLocalState_tr_snd
  handshakeKeysAt_append_done handshakeKeysAt_append_nonDone handshakeKeysAt_append_other
  isCurrentSnapshot_append_non_st isCurrentSnapshot_append_self le_append2 le_append_of_le
  logEvent_fst logEvent_snd logSkippedKeys_isSome pqxdhKdf_ck_ne_kdfCk_fst
  preservesWith_aliceHandshake preservesWith_bobHandshake reachable_ind_standard someEventB_of_at?
  trStateStoredAt_append_other trStateStoredAt_append_same x25519LowOrder_dhPk)
open Symbolic.Proofs.Tests.Shared.Composed.Adversary
  (advCoins advDhsA advForgedBobKeys advIkA advIkB advPlain advPqSk advSetup advSpkB advSpkSk ak_chain_ck
   ak_chain_ck_comm ak_concat ak_dhPk ak_encMsg ak_lit ak_net ak_seed ak_spqrInit bobFinishTr breakDHTr
   breakDHTr_reach compIkTr exposeCkr_reach exposeRk_reach forgedBobStartTr forgedBundlePrefix
   forgedPreKeyPrefix forgedPreKeyStage2 forgedSpqrKey invertDH_reach_sk invertTr isAliceDoneAny
   isAnyTRExposure isBrokenDH isBrokenDH_imp isBrokenKEM isCompIK isCompPQ mem_trEvIdx
   not_loggedBefore_of_singleton sendAttacker_reach stFakeMsg0 trEvIdx trEvIdx_encTr trIKA trIKA_pre
   trIKB trIKB_out trIKB_pre witIKA_bundle witIKB_bundle)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (cA0 coins0 dhsA evIdx evIdx_t4_false ikA ikB isCompromise key0 keys1 m0 mem_evIdx not_logged o1 pqskB
   spkB stA0 stA1 t1_eq t2_eq t3_eq t4 t4_eq t4_facts t4_ikA_at t4_ikB_at t4_length t5 t5_aliceDone_at
   t5_length t5_reach t5_stA0_at t6 t6_length t6_reach)
open Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas (spqrRecv_init_zero spqrRecv_not_init)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (EvP EvT NetE RndE Runs
  Runs.messageDecrypt_noRatchet Runs.messageDecrypt_ratchet Runs.messageEncrypt StT aliceOut
  aliceSt aliceTr aliceTrOpt aliceTrOpt_le bobSt0 dec_ok dhPk_rnd_ne encMsg encSig encSt encTr
  encTr_le encTr_mk_at encTr_msg_at encTr_pq_pre encTr_st_at evIdxOf_aliceTrOpt_false
  evIdxOf_encTr_pq exposeCkrTr exposeRkTr expose_ev_at expose_le expose_len expose_net_at
  genPQPrekeyTr genSignedPrekeyTr isCurrentSnapshot_encTr_self mac_ok messageDecrypt_reachable
  messageEncrypt_reachable notInit_send parse_encMsg ratchetState reach_of_runs recvKey recvSt
  registerIdentityTr rnd runs_cast skipTr_zero)
open Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon (FSQueryP IsChainRoot PCSQueryP
  TREntry TestTracePredicates chainKeyAt_add chainKeyAt_root_inj chainKeyAt_succ_eq_kdfCk_fst
  createChain_fst_inj createChain_snd_inj eventLogged_append_ev eventLogged_append_other
  isChainRoot_createChain_snd isChainRoot_pqxdhKdf_ck kdfCk_snd_inj mkTestTracePredicates
  not_chainKeyAt_eq_of_root pqxdhKdf_ck_ne_createChain_snd pqxdhKdf_rk_ne_createChain_fst
  saltDepth saltDepth_chainKeyAt saltDepth_kdfCk_snd saltDepth_rnd)
open Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRPCSTraces (evIdxOf_encTr_tr_false
  knows_encMsg_ratchetKey)

/-!
# Shared Witness Traces and Reachable-Trace Invariants for `Compromised` and `Handshake`

Constructs the witness traces (`trCKr`, `trHrcRk`, `trHrcCk`, `trIKA`, `trBDH`) and proves the
unified reachable-trace invariant establishing `honestDH_event_imp_stored`, `not_dhs_excuses_msgKey`,
`exposedCKs_handshakeCk_dead_shared`, and `exposedRK_handshakeRk_dead_shared`.
-/

section

open DY DY.DiffieHellman DY.PQKem DY.Libsignal DY.Libsignal.Composed DY.Libsignal.Composed.Security
open DY.Libsignal.TripleRatchet
  (RecvChain SessionInfo KeyDir createChain kdfCk chainKeyAt DerivesMsgKey RootDescends DerivesChain
   maxReceiverChains x25519LowOrder findRecvChain setRecvChain recvChainFor consumeMessageKey TRState
   TREvent TRSignalMsg spqrA2B spqrB2A ensureReceiverChain logSkippedKeys logMessageKeyAndStore
   traceLength)
open DY.Libsignal.TripleRatchet.Cheval
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys serializedIk AliceHandshakeOut BobHandshakeOut
  pqxdhKdf HandshakeKeysAt HandshakeWasCompromisedAt)

/-! ## Shared Helpers and Computable Event Filters -/

theorem not_fsQuery_of_no_compromised {P : TestTracePredicates} {mk : Bytes}
    (hmk : P.MessageKey mk) (hknow : P.AttackerKnows mk) (hno : ∀ k, ¬ P.Compromised k) :
    ¬ FSQueryP P := fun hfs => by
  rcases hfs mk hmk hknow with h | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ <;> exact hno _ h

theorem fsQuery_mono_compromised {P₁ P₂ : TestTracePredicates}
    (hmk : ∀ k, P₂.MessageKey k → P₁.MessageKey k) (hknow : ∀ k, P₂.AttackerKnows k → P₁.AttackerKnows k)
    (hcomp : ∀ k, P₁.Compromised k → P₂.Compromised k) (hfs : FSQueryP P₁) : FSQueryP P₂ :=
  fun mk hm hk => match hfs mk (hmk mk hm) (hknow mk hk) with
    | .inl hc => .inl (hcomp mk hc)
    | .inr (.inl ⟨ck, hd, hc⟩) => .inr (.inl ⟨ck, hd, hcomp ck hc⟩)
    | .inr (.inr ⟨rk, ck, hdc, hd, hc⟩) => .inr (.inr ⟨rk, ck, hdc, hd, hcomp rk hc⟩)

theorem pcsQuery_mono_compromised {P₁ P₂ : TestTracePredicates}
    (hmk : ∀ k, P₂.MessageKey k → P₁.MessageKey k) (hknow : ∀ k, P₂.AttackerKnows k → P₁.AttackerKnows k)
    (hdh : ∀ k, P₂.HonestDH k → P₁.HonestDH k) (hcomp : ∀ k, P₁.Compromised k → P₂.Compromised k)
    (hpcs : PCSQueryP P₁) : PCSQueryP P₂ :=
  fun mk rk_prev ownSk peerSk hm hk hown hpeer hstep =>
    match hpcs mk rk_prev ownSk peerSk (hmk mk hm) (hknow mk hk) (hdh ownSk hown) (hdh peerSk hpeer) hstep with
    | .inl hc => .inl (hcomp mk hc)
    | .inr (.inl ⟨ck, hd, hc⟩) => .inr (.inl ⟨ck, hd, hcomp ck hc⟩)
    | .inr (.inr (.inl ⟨rk, ck, hr, hdc, hd, hc⟩)) => .inr (.inr (.inl ⟨rk, ck, hr, hdc, hd, hcomp rk hc⟩))
    | .inr (.inr (.inr ⟨⟨rk, hr, hc⟩, hsk⟩)) =>
        .inr (.inr (.inr ⟨⟨rk, hr, hcomp rk hc⟩, hsk.elim (.inl ∘ hcomp _) (.inr ∘ hcomp _)⟩))

private theorem t4_le_t5 : t4 ≤ t5 := aliceTrOpt_le _ _ _ _ _ _ _ _
private theorem t5_le_t6 : t5 ≤ t6 := encTr_le _ _ _ _ _
private theorem t5_cur_30 : TripleRatchet.isCurrentSnapshot t5 30 = true := by
  dsimp only [t5, aliceTr, aliceTrOpt]
  exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, t4_length])
private theorem t6_cur_36 : TripleRatchet.isCurrentSnapshot t6 36 = true :=
  isCurrentSnapshot_encTr_self t5 "alice" 30 stA0 key0 (by rw [t5_length])
private theorem t6_stA1_at : t6.at? 36 = some (StT "alice" stA1) :=
  encTr_st_at t5 "alice" 30 stA0 stA1 key0 (by rw [t5_length]; rfl) (by rw [t5_length])
private theorem t6_msg0_at : t6.at? 37 = some (NetE (encMsg stA0 coins0 key0 m0)) :=
  encTr_msg_at t5 "alice" 30 stA0 coins0 key0 m0 (by rw [t5_length]) (by rw [t5_length]) (by rw [t5_length])

private theorem trIKB_pre_len : trIKB_pre.length = 28 := by
  dsimp only [trIKB_pre, forgedBundlePrefix, compIkTr, advSetup]; simp only [dylean_trace_simps, t4_length]
private theorem trIKB_len : trIKB.length = 37 := by
  dsimp only [trIKB, aliceTr]; simp only [dylean_trace_simps, trIKB_pre_len]
private theorem t4_le_trIKB : t4 ≤ trIKB := Trace.le_trans _ _ _
  (by dsimp only [trIKB_pre, forgedBundlePrefix, compIkTr, advSetup]; dy_le) (aliceTrOpt_le _ _ _ _ _ _ _ _)
private theorem trIKB_st_at : trIKB.at? 36 = some (StT "alice" (aliceSt "bob" trIKB_out (rnd 30 32))) := by
  rw [show (30 : Nat) = trIKB_pre.length + 2 by rw [trIKB_pre_len]]
  dsimp only [trIKB, aliceTr, aliceTrOpt]
  exact at?_append_at _ _ (by simp only [dylean_trace_simps, trIKB_pre_len])
private theorem trIKB_cur_36 : TripleRatchet.isCurrentSnapshot trIKB 36 = true := by
  dsimp only [trIKB, aliceTr, aliceTrOpt]
  exact isCurrentSnapshot_append_self _ _ _ (by simp only [dylean_trace_simps, trIKB_pre_len])

private theorem evIdxOf_t5_tr (p : TREvent → Bool)
    (h : ∀ a b c d, p (.InitSession a b c d) = false := by intros; rfl) :
    evIdxOf TREvent t5 p = [] := by
  dsimp only [t5, aliceTr, aliceTrOpt]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ (h _ _ _ _)]; dy_ev_peel
  rw [t4_eq]; dsimp only [genPQPrekeyTr]; dy_ev_peel
  rw [t3_eq]; dsimp only [genSignedPrekeyTr]; dy_ev_peel
  rw [t2_eq]; dsimp only [registerIdentityTr]; dy_ev_peel
  rw [t1_eq]; dsimp only [registerIdentityTr]; dy_ev_peel; exact evIdxOf_nil _ _

@[expose] def isNonCksExposure : TREvent → Bool
  | .ExposedRK .. | .ExposedDHs .. | .ExposedCKr .. | .ExposedMK .. => true | _ => false
@[expose] def isNonCkrExposure : TREvent → Bool
  | .ExposedRK .. | .ExposedDHs .. | .ExposedCKs .. | .ExposedMK .. => true | _ => false
@[expose] def isNonMkExposure : TREvent → Bool
  | .ExposedRK .. | .ExposedDHs .. | .ExposedCKs .. | .ExposedCKr .. => true | _ => false
@[expose] def isNonRkExposure : TREvent → Bool
  | .ExposedDHs .. | .ExposedCKs .. | .ExposedCKr .. | .ExposedMK .. => true | _ => false
@[expose] def isAnyBobDone : PQXDHEvent → Bool | .BobDone .. => true | _ => false

/-! ## Forged Message on Alice's Initial Receiving Chain and `trCKr` -/

private def stFakeCk (ikBPk ikAPk spkSk ck : Bytes) : TRState :=
  { peer := "alice", myIk := serializedIk ikBPk, peerIk := serializedIk ikAPk,
    rk := advPlain, dhs := spkSk, cks := ck, ns := 0, pn := 0, sid := advPlain,
    initiator := false, rIdx := 1, recv := [], spqr := Spqr.spqrInit advPlain spqrB2A }

private def msgFakeCk (ikBPk ikAPk spkSk ck : Bytes) : Bytes :=
  encMsg (stFakeCk ikBPk ikAPk spkSk ck) advCoins Spqr.zeroKey advPlain

private theorem msgFakeCk_knows {tr : ExecTrace} {ikBPk ikAPk spkSk ck : Bytes}
    (hck : ck.AttackerKnows tr) (hspk : (dhPk spkSk).AttackerKnows tr)
    (hikB : ikBPk.AttackerKnows tr) (hikA : ikAPk.AttackerKnows tr) :
    (msgFakeCk ikBPk ikAPk spkSk ck).AttackerKnows tr :=
  ak_encMsg hck hspk (ak_spqrInit (ak_lit _) (ak_lit _))
    (ak_concat (ak_lit _) hikB) (ak_concat (ak_lit _) hikA) (ak_lit _) (ak_lit _) (ak_lit _)

private def recvInitialCkTr (tr : ExecTrace) (o : AliceHandshakeOut) (dhs : Bytes) (stH : Nat)
    (spkSk : Bytes) : ExecTrace :=
  let st := aliceSt "bob" o dhs
  let sig := encSig (stFakeCk o.ikB o.ikA spkSk o.keys.ck) advCoins Spqr.zeroKey advPlain
  let c' : RecvChain := { ratchetKey := o.spk, chainKey := (kdfCk o.keys.ck).1, index := 1, rIdx := 1 }
  let stOut : TRState := { st with recv := [c'], spqr := recvSt (Spqr.spqrInit o.keys.pqr spqrA2B) sig.pqRatchet }
  let tr0 := (tr.append (NetE (msgFakeCk o.ikB o.ikA spkSk o.keys.ck))).append (NetE Spqr.zeroKey)
  ((tr0.append (EvT (.Received "alice" "bob" (dhPk spkSk) 0 advPlain))).append
    (EvT (.MessageKey (st.sessionInfo "alice") .receiver (kdfCk o.keys.ck).2 Spqr.zeroKey 0 1 stH))).append
    (StT "alice" stOut)

private theorem recvInitialCkTr_le (tr : ExecTrace) (o : AliceHandshakeOut) (dhs : Bytes)
    (stH : Nat) (spkSk : Bytes) : tr ≤ recvInitialCkTr tr o dhs stH spkSk := by
  dsimp only [recvInitialCkTr]; dy_le

private theorem recvInitialCkTr_mk_at (tr : ExecTrace) (o : AliceHandshakeOut) (dhs : Bytes)
    (stH : Nat) (spkSk : Bytes) {n3 : Nat} (h3 : tr.length + 3 = n3) :
    (recvInitialCkTr tr o dhs stH spkSk).at? n3 =
      some (EvT (.MessageKey ((aliceSt "bob" o dhs).sessionInfo "alice") .receiver
        (kdfCk o.keys.ck).2 Spqr.zeroKey 0 1 stH)) := by
  subst h3; dsimp only [recvInitialCkTr]; dy_at []

private theorem evIdx_recvInitialCkTr_pq (tr : ExecTrace) (o : AliceHandshakeOut) (dhs : Bytes)
    (stH : Nat) (spkSk : Bytes) (p : PQXDHEvent → Bool) :
    evIdx (recvInitialCkTr tr o dhs stH spkSk) p = evIdx tr p := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [recvInitialCkTr]; dy_ev_peel; rfl

private theorem evIdx_recvInitialCkTr_tr (tr : ExecTrace) (o : AliceHandshakeOut) (dhs : Bytes)
    (stH : Nat) (spkSk : Bytes) (p : TREvent → Bool)
    (hr : ∀ a b c d e, p (.Received a b c d e) = false := by intros; rfl)
    (hm : ∀ a c d e f g, p (.MessageKey a .receiver c d e f g) = false := by intros; rfl) :
    trEvIdx (recvInitialCkTr tr o dhs stH spkSk) p = trEvIdx tr p := by
  change evIdxOf TREvent _ _ = _; dsimp only [recvInitialCkTr]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ (hm _ _ _ _ _ _), evIdxOf_append_ev_false _ _ _ (hr _ _ _ _ _)]
  dy_ev_peel; rfl

private theorem runs_recvInitialCk {tr : ExecTrace} {o : AliceHandshakeOut} {dhs : Bytes}
    {stH : Nat} {spkSk : Bytes}
    (hst : (tr.append (NetE (msgFakeCk o.ikB o.ikA spkSk o.keys.ck))).at? stH =
      some (StT "alice" (aliceSt "bob" o dhs))) (hspkEq : o.spk = dhPk spkSk) :
    Runs (TripleRatchet.messageDecrypt "alice" stH tr.length (tr.length + 1) 0)
      (tr.append (NetE (msgFakeCk o.ikB o.ikA spkSk o.keys.ck)))
      (tr.length + 4) (recvInitialCkTr tr o dhs stH spkSk) := by
  let st := aliceSt "bob" o dhs
  let stF := stFakeCk o.ikB o.ikA spkSk o.keys.ck
  let sig := encSig stF advCoins Spqr.zeroKey advPlain
  let c : RecvChain := { ratchetKey := o.spk, chainKey := o.keys.ck, index := 0, rIdx := 1 }
  let c' : RecvChain := { c with chainKey := (kdfCk o.keys.ck).1, index := 1 }
  let spqr' := recvSt (Spqr.spqrInit o.keys.pqr spqrA2B) sig.pqRatchet
  have hfind : findRecvChain st.recv sig.ratchetKey = some c := by
    simp [findRecvChain, st, aliceSt, sig, encSig, stF, stFakeCk, c, hspkEq]
  have hset : setRecvChain st.recv c' = [c'] := by simp [setRecvChain, st, aliceSt, c', c]
  have hrecv : Spqr.spqrRecv st.spqr sig.pqRatchet 0 = some (spqr', Spqr.zeroKey) :=
    spqrRecv_init_zero o.keys.pqr sig.pqRatchet .a2b (bytesToLiteral_spqrSendMsg stF.spqr advCoins)
  exact runs_cast (Runs.messageDecrypt_noRatchet (st := st) (msg := sig)
    (t := msgFakeCk o.ikB o.ikA spkSk o.keys.ck) (c := c) (c' := c') (pq := Spqr.zeroKey)
    (seed := (kdfCk o.keys.ck).2) (m := advPlain) hst (at?_append_at tr _ rfl) (parse_encMsg _ _ _ _)
    rfl hfind rfl hrecv (at?_append_at (tr.append _) _ (by simp only [dylean_trace_simps]))
    (mac_ok rfl rfl rfl) (dec_ok rfl) (stOut := { st with recv := [c'], spqr := spqr' }) (by rw [hset]))
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; simp only [dylean_trace_simps])
    (by rw [skipTr_zero _ _ _ _ _ _ rfl]; rfl)

private def trCKr0 : ExecTrace := exposeCkrTr t5 "alice" stA0 cA0
def trCKr : ExecTrace := recvInitialCkTr trCKr0 o1 dhsA 30 spkB
abbrev mkCKr : Bytes := (kdfCk keys1.ck).2

theorem trCKr_reach : trCKr.Reachable reachability := by
  have r0 : trCKr0.Reachable reachability := exposeCkr_reach (stH := 30) (pk := dhPk spkB)
    t5_reach t5_stA0_at (by simp [findRecvChain, stA0, aliceSt, o1, cA0]; rfl)
  have hle0 : t4 ≤ trCKr0 := Trace.le_trans _ _ _ t4_le_t5 (expose_le _ _ _)
  have r1 := sendAttacker_reach r0 (msgFakeCk_knows
    (ak_net (i := 32) (expose_net_at t5 _ keys1.ck (by rw [t5_length])))
    (ak_net (i := 14) (at?_mono hle0 t4_facts.2.2.2.2.2.1))
    (ak_net (i := 7) (at?_mono hle0 t4_ikB_at)) (ak_net (i := 2) (at?_mono hle0 t4_ikA_at)))
  exact reach_of_runs (runs_recvInitialCk (at?_mono (le_append_of_le (expose_le _ _ _) _) t5_stA0_at) rfl)
    (messageDecrypt_reachable r1 (by dsimp only [trCKr0, exposeCkrTr]; dy_cur_non_st t5_cur_30))

theorem trCKr_msgKey : (mkTestTracePredicates trCKr).MessageKey mkCKr :=
  ⟨Spqr.zeroKey, stA0.sessionInfo "alice", .receiver, 0, 1, 30, 36,
    eventLoggedAt_of_at? (recvInitialCkTr_mk_at trCKr0 o1 dhsA 30 spkB
      (by simp only [trCKr0, exposeCkrTr, expose_len, t5_length]))⟩

theorem trCKr_knows_mkCKr : mkCKr.AttackerKnows trCKr :=
  ak_seed (ak_net (i := 32)
    (at?_mono (recvInitialCkTr_le _ _ _ _ _) (expose_net_at t5 _ keys1.ck (by rw [t5_length]))))

theorem trCKr_compromise_indices : evIdx trCKr isCompromise = [] := by
  rw [trCKr, evIdx_recvInitialCkTr_pq]; change evIdxOf PQXDHEvent _ _ = _
  dsimp only [trCKr0, exposeCkrTr]; dy_ev_peel; dsimp only [t5, aliceTr]
  rw [evIdxOf_aliceTrOpt_false (p := isCompromise)]; exact evIdx_t4_false _

theorem trCKr_nonCkr_indices : trEvIdx trCKr isNonCkrExposure = [] := by
  rw [trCKr, evIdx_recvInitialCkTr_tr (p := isNonCkrExposure)]
  change evIdxOf TREvent _ _ = _; dsimp only [trCKr0, exposeCkrTr]; dy_ev_peel
  exact evIdxOf_t5_tr _

/-! ## Witness Traces for `HandshakeRootCompromised` (`trHrcRk`, `trHrcCk`, `trIKA`) -/

theorem handshakeKeysAt_of_aliceSingleton {tr : ExecTrace} {idx : Nat}
    {a b : Participant} {ikA ikB spk pqpk ek ct : Bytes} {opk : Option Bytes}
    {keys0 : HandshakeKeys} (halice : evIdx tr isAliceDoneAny = [idx])
    (hbob : evIdx tr isAnyBobDone = [])
    (hat : tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys0) idx)
    {j : Nat} {keys : HandshakeKeys} (h : HandshakeKeysAt tr j keys) : j = idx ∧ keys = keys0 := by
  rcases h with ⟨_, _, _, _, _, _, _, ⟨_, _, hj⟩ | ⟨_, _, hj⟩⟩
  · have hm := mem_evIdx hj (p := isAliceDoneAny) rfl
    rw [halice, List.mem_singleton] at hm; subst hm
    rw [DY.Trace.EventLoggedAt_eq_1] at hj hat; rw [hat] at hj; cases hj; exact ⟨rfl, rfl⟩
  · exact False.elim (not_logged hbob (e := .BobDone ..) rfl ⟨j, hj⟩)

private theorem evIdx_trIKB_bobDone : evIdx trIKB isAnyBobDone = [] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trIKB, aliceTr]
  rw [evIdxOf_aliceTrOpt_false (p := isAnyBobDone)]
  dsimp only [trIKB_pre, forgedBundlePrefix, compIkTr, advSetup]; dy_ev_peel
  exact evIdx_t4_false _

private theorem evIdx_trIKB_brokenDH : evIdx trIKB isBrokenDH = [] := witIKB_bundle.1.evIdx_eq isBrokenDH_imp

private theorem evIdx_trIKB_aliceDone : evIdx trIKB isAliceDoneAny = [33] := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [trIKB, aliceTr, aliceTrOpt]; dy_ev_peel
  rw [evIdxOf_append_ev, show isAliceDoneAny _ = true from rfl]; dy_ev_peel
  dsimp only [trIKB_pre, forgedBundlePrefix, compIkTr, advSetup]; dy_ev_peel
  rw [show evIdxOf PQXDHEvent t4 isAliceDoneAny = [] from evIdx_t4_false _]
  simp only [dylean_trace_simps, t4_length]; rfl

abbrev dhsA_ikb : Bytes := rnd 30 32
@[expose] def stA_ikb : TRState := aliceSt "bob" trIKB_out dhsA_ikb
private def pqHrcRk : Bytes := (Spqr.spqrSend stA_ikb.spqr (rnd 38 32)).2.1
def trHrcRk : ExecTrace := encTr trIKB "alice" 36 stA_ikb pqHrcRk
abbrev mkHrcRk : Bytes := (kdfCk stA_ikb.cks).2

theorem trHrcRk_reach : trHrcRk.Reachable reachability :=
  reach_of_runs (Runs.messageEncrypt (tr := trIKB) (stH := 36) (pqH := 39) (st := stA_ikb) (pq := pqHrcRk)
    trIKB_st_at (by decide) (encTr_pq_pre trIKB stA_ikb pqHrcRk (by rw [trIKB_len]; rfl) (by rw [trIKB_len])))
    (messageEncrypt_reachable witIKB_bundle.1.reach trIKB_cur_36)

theorem trHrcRk_msgKey : (mkTestTracePredicates trHrcRk).MessageKey mkHrcRk :=
  ⟨pqHrcRk, stA_ikb.sessionInfo "alice", .sender, 0, 1, 36, 41,
    eventLoggedAt_of_at? (encTr_mk_at trIKB "alice" 36 stA_ikb pqHrcRk mkHrcRk rfl (by rw [trIKB_len]))⟩

theorem trHrcRk_knows_mkHrcRk : mkHrcRk.AttackerKnows trHrcRk :=
  ak_seed (ak_chain_ck_comm (Bytes.AttackerKnows_le _ _ _ (encTr_le _ _ _ _ _) (witIKB_bundle.2.2 (.inl rfl)))
    (knows_encMsg_ratchetKey (i := 43) (encTr_msg_at trIKB "alice" 36 stA_ikb (rnd 38 32) pqHrcRk
      (rnd 37 32) (by rw [trIKB_len]) (by rw [trIKB_len]) (by rw [trIKB_len]))) (ak_lit _))

theorem trHrcRk_trExposure_indices : trEvIdx trHrcRk isAnyTRExposure = [] :=
  (trEvIdx_encTr _ _ _ _ _).trans witIKB_bundle.1.trExpNil
theorem trHrcRk_brokenDH_indices : evIdx trHrcRk isBrokenDH = [] :=
  (evIdxOf_encTr_pq ..).trans evIdx_trIKB_brokenDH
theorem trHrcRk_bobDone_indices : evIdx trHrcRk isAnyBobDone = [] :=
  (evIdxOf_encTr_pq ..).trans evIdx_trIKB_bobDone
theorem trHrcRk_aliceDone_indices : evIdx trHrcRk isAliceDoneAny = [33] :=
  (evIdxOf_encTr_pq ..).trans evIdx_trIKB_aliceDone
theorem trHrcRk_aliceDone_at :
    trHrcRk.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk advIkA) (dhPk advIkB)
      (dhPk advSpkSk) (kemPk advPqSk) none trIKB_out.ek trIKB_out.ct trIKB_out.keys) 33 :=
  eventLoggedAt_mono (encTr_le _ _ _ _ _) witIKB_bundle.2.1

def trHrcCk : ExecTrace := recvInitialCkTr trIKB trIKB_out dhsA_ikb 36 advSpkSk
abbrev mkHrcCk : Bytes := (kdfCk trIKB_out.keys.ck).2

theorem trHrcCk_reach : trHrcCk.Reachable reachability :=
  reach_of_runs (runs_recvInitialCk (at?_mono (Trace.append_le _ _) trIKB_st_at) rfl)
    (messageDecrypt_reachable
      (sendAttacker_reach witIKB_bundle.1.reach (msgFakeCk_knows (witIKB_bundle.2.2 (.inr (.inl rfl)))
        (ak_dhPk (ak_lit _)) (ak_net (at?_mono t4_le_trIKB t4_ikB_at))
        (ak_net (at?_mono t4_le_trIKB t4_ikA_at))))
      (isCurrentSnapshot_append_non_st _ rfl trIKB_cur_36))

theorem trHrcCk_msgKey : (mkTestTracePredicates trHrcCk).MessageKey mkHrcCk :=
  ⟨Spqr.zeroKey, stA_ikb.sessionInfo "alice", .receiver, 0, 1, 36, 40,
    eventLoggedAt_of_at? (recvInitialCkTr_mk_at trIKB trIKB_out dhsA_ikb 36 advSpkSk (by rw [trIKB_len]))⟩

theorem trHrcCk_knows_mkHrcCk : mkHrcCk.AttackerKnows trHrcCk :=
  ak_seed (Bytes.AttackerKnows_le _ _ _ (recvInitialCkTr_le _ _ _ _ _) (witIKB_bundle.2.2 (.inr (.inl rfl))))

theorem trHrcCk_trExposure_indices : trEvIdx trHrcCk isAnyTRExposure = [] :=
  (evIdx_recvInitialCkTr_tr (p := isAnyTRExposure) ..).trans witIKB_bundle.1.trExpNil
theorem trHrcCk_brokenDH_indices : evIdx trHrcCk isBrokenDH = [] :=
  (evIdx_recvInitialCkTr_pq ..).trans evIdx_trIKB_brokenDH
theorem trHrcCk_bobDone_indices : evIdx trHrcCk isAnyBobDone = [] :=
  (evIdx_recvInitialCkTr_pq ..).trans evIdx_trIKB_bobDone
theorem trHrcCk_aliceDone_indices : evIdx trHrcCk isAliceDoneAny = [33] :=
  (evIdx_recvInitialCkTr_pq ..).trans evIdx_trIKB_aliceDone
theorem trHrcCk_aliceDone_at :
    trHrcCk.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk advIkA) (dhPk advIkB)
      (dhPk advSpkSk) (kemPk advPqSk) none trIKB_out.ek trIKB_out.ct trIKB_out.keys) 33 :=
  eventLoggedAt_mono (recvInitialCkTr_le _ _ _ _ _) witIKB_bundle.2.1

abbrev stB00_ika : TRState :=
  bobSt0 "alice" advIkB advSpkB (dhPk advIkA) advForgedBobKeys
    (encSig (stFakeMsg0 (dhPk advIkA) (dhPk advIkB) (dhPk advSpkB) advForgedBobKeys)
      advCoins (forgedSpqrKey advForgedBobKeys) advPlain)
abbrev stB0'_ika : TRState := (ratchetState stB00_ika (dhPk advDhsA) (rnd 27 32)).1
abbrev cB_ika : RecvChain := (ratchetState stB00_ika (dhPk advDhsA) (rnd 27 32)).2
abbrev mkIKA : Bytes := (kdfCk cB_ika.chainKey).2

theorem trIKA_msgKey : (mkTestTracePredicates trIKA).MessageKey mkIKA := by
  have hl : trIKA_pre.length = 27 := by
    dsimp only [trIKA_pre, forgedPreKeyPrefix, forgedPreKeyStage2, compIkTr, advSetup]
    simp only [dylean_trace_simps, t4_length]
  refine ⟨forgedSpqrKey advForgedBobKeys, stB0'_ika.sessionInfo "bob", .receiver, 0, 2, 35, 34,
    eventLoggedAt_of_at? ?_⟩
  dsimp only [trIKA, forgedBobStartTr, bobFinishTr]; simp only [dylean_trace_simps, hl]; dy_at [hl]

theorem trIKA_knows_mkIKA : mkIKA.AttackerKnows trIKA :=
  have ht4 : t4 ≤ trIKA := by
    dsimp only [trIKA, forgedBobStartTr, bobFinishTr, trIKA_pre, forgedPreKeyPrefix,
      forgedPreKeyStage2, compIkTr, advSetup]; dy_le
  ak_seed (ak_chain_ck_comm (witIKA_bundle.2.2.1 (.inl rfl))
    (ak_net (at?_mono ht4 t4_facts.2.2.2.2.2.1)) (ak_lit _))

/-! ## Witness Trace `trBDH` -/

private def trBDH1 : ExecTrace := exposeRkTr t6 "alice" stA1
private def trBDH2 : ExecTrace := trBDH1.append (NetE (dhPk dhsA))
private def trBDH3 : ExecTrace := breakDHTr trBDH2
private def trBDH4 : ExecTrace := invertTr trBDH3 dhsA

private def stFakeBDH : TRState :=
  { peer := "alice", myIk := serializedIk (dhPk ikB), peerIk := serializedIk (dhPk ikA),
    rk := advPlain, dhs := dhsA, cks := (createChain stA0.rk (dhPk dhsA) dhsA).2,
    ns := 0, pn := 0, sid := advPlain, initiator := false, rIdx := 1, recv := [],
    spqr := Spqr.spqrInit advPlain spqrB2A }

private def msgBDH : Bytes := encMsg stFakeBDH advCoins (dhPk ikA) advPlain
private def sigBDH : TRSignalMsg := encSig stFakeBDH advCoins (dhPk ikA) advPlain
private def trBDH5 : ExecTrace := trBDH4.append (NetE msgBDH)

abbrev dhsBDH : Bytes := rnd 44 32
private def stBDH' : TRState := (ratchetState stA1 (dhPk dhsA) dhsBDH).1
@[expose] def cBDH : RecvChain := (ratchetState stA1 (dhPk dhsA) dhsBDH).2
private def cBDH' : RecvChain := { cBDH with chainKey := (kdfCk cBDH.chainKey).1, index := 1 }
private def stBDH_out : TRState :=
  { stBDH' with recv := [cA0, cBDH'], spqr := recvSt stA1.spqr sigBDH.pqRatchet }
abbrev mkBDH : Bytes := (kdfCk cBDH.chainKey).2

def trBDH : ExecTrace :=
  let tr1 := (((trBDH5.append (RndE 32)).append (NetE (recvKey stA1.spqr sigBDH.pqRatchet))).append
    (EvT (.DHRatchet "alice" "bob" (dhPk dhsA) (dhPk dhsBDH)))).append
    (EvT (.HonestDH (stBDH'.sessionInfo "alice") dhsBDH 1))
  ((tr1.append (EvT (.Received "alice" "bob" (dhPk dhsA) 0 advPlain))).append
    (EvT (.MessageKey (stBDH'.sessionInfo "alice") .receiver mkBDH (dhPk ikA) 0 3 36))).append
    (StT "alice" stBDH_out)

private theorem trBDH_lens : trBDH1.length = 40 ∧ trBDH4.length = 43 ∧ trBDH5.length = 44 := by
  have h1 : trBDH1.length = 40 := by simp only [trBDH1, exposeRkTr, expose_len, t6_length]
  have h4 : trBDH4.length = 43 := by
    dsimp only [trBDH4, invertTr, trBDH3, breakDHTr, trBDH2]; simp only [dylean_trace_simps, h1]
  exact ⟨h1, h4, by dsimp only [trBDH5]; simp only [dylean_trace_simps, h4]⟩

private theorem trBDH_les :
    trBDH1 ≤ trBDH4 ∧ trBDH2 ≤ trBDH4 ∧ t4 ≤ trBDH4 ∧ t6 ≤ trBDH5 ∧ trBDH5 ≤ trBDH ∧ trBDH4 ≤ trBDH := by
  have h24 : trBDH2 ≤ trBDH4 := by dsimp only [trBDH4, invertTr, trBDH3, breakDHTr]; dy_le
  have h14 : trBDH1 ≤ trBDH4 := Trace.le_trans _ _ _ (Trace.append_le _ _) h24
  have h64 : t6 ≤ trBDH4 := Trace.le_trans _ _ _ (expose_le _ _ _) h14
  have h5 : trBDH5 ≤ trBDH := by dsimp only [trBDH]; dy_le
  exact ⟨h14, h24, Trace.le_trans _ _ _ t4_le_t5 (Trace.le_trans _ _ _ t5_le_t6 h64),
    le_append_of_le h64 _, h5, Trace.le_trans _ _ _ (Trace.append_le _ _) h5⟩

private theorem trBDH1_rk_at : trBDH1.at? 39 = some (NetE stA0.rk) :=
  expose_net_at t6 _ stA1.rk (by rw [t6_length])
private theorem trBDH2_pk_at : trBDH2.at? 40 = some (NetE (dhPk dhsA)) :=
  at?_append_at trBDH1 _ trBDH_lens.1
private theorem trBDH4_sk_at : trBDH4.at? 42 = some (NetE dhsA) :=
  at?_append_at trBDH3 _ (by
    dsimp only [trBDH3, breakDHTr, trBDH2]; simp only [dylean_trace_simps, trBDH_lens.1])

theorem trBDH_reach : trBDH.Reachable reachability := by
  have r1 := exposeRk_reach (stH := 36) t6_reach t6_stA1_at
  have r2 := sendAttacker_reach r1 (knows_encMsg_ratchetKey (i := 37) (at?_mono (expose_le _ _ _) t6_msg0_at))
  have r4 := invertDH_reach_sk (pkIdx := 40) (breakDHTr_reach r2)
    (someEventB_of_at? (Trace.at?_append _ _) rfl) (at?_mono (Trace.append_le _ _) trBDH2_pk_at)
  have h40 := at?_mono trBDH_les.2.1 trBDH2_pk_at
  have r5 : trBDH5.Reachable reachability := sendAttacker_reach r4 (ak_encMsg
    (ak_chain_ck (ak_net (at?_mono trBDH_les.1 trBDH1_rk_at)) (ak_net h40) (ak_net trBDH4_sk_at))
    (ak_net h40) (ak_spqrInit (ak_lit _) (ak_lit _))
    (ak_concat (ak_lit _) (ak_net (at?_mono trBDH_les.2.2.1 t4_ikB_at)))
    (ak_concat (ak_lit _) (ak_net (at?_mono trBDH_les.2.2.1 t4_ikA_at)))
    (ak_lit _) (ak_net (at?_mono trBDH_les.2.2.1 t4_ikA_at)) (ak_lit _))
  have hne : dhPk spkB ≠ dhPk dhsA := dhPk_rnd_ne (by decide)
  have ho1 : o1.spk = dhPk spkB := rfl
  have hset : setRecvChain stBDH'.recv cBDH' = [cA0, cBDH'] := by
    simp [setRecvChain, stBDH', ratchetState, cBDH', cBDH, stA1, encSt, stA0, aliceSt, cA0,
      ho1, hne, maxReceiverChains]
  have hfind : findRecvChain stA1.recv (dhPk dhsA) = none := by
    simp [findRecvChain, stA1, encSt, stA0, aliceSt, ho1, hne]
  have hruns : Runs (TripleRatchet.messageDecrypt "alice" 36 43 2 1) trBDH5 50 trBDH :=
    runs_cast (Runs.messageDecrypt_ratchet (st := stA1) (st' := stBDH') (c := cBDH) (c' := cBDH')
      (msg := sigBDH) (t := msgBDH) (pq := dhPk ikA) (seed := mkBDH) (m := advPlain)
      (at?_mono trBDH_les.2.2.2.1 t6_stA1_at) (at?_append_at trBDH4 _ trBDH_lens.2.1)
      (parse_encMsg _ _ _ _) rfl hfind (x25519LowOrder_dhPk dhsA) (by rw [trBDH_lens.2.2]; rfl) rfl
      (spqrRecv_not_init _ _ _ (notInit_send stA0.spqr coins0)
        (bytesToLiteral_spqrSendMsg stFakeBDH.spqr advCoins))
      (at?_mono (le_append2 (le_append_of_le trBDH_les.2.2.1 _) _ _) t4_ikA_at)
      (mac_ok rfl rfl rfl) (dec_ok rfl) (stOut := stBDH_out) (by rw [hset]; rfl))
      (by rw [skipTr_zero _ _ _ _ _ _ rfl]; simp only [dylean_trace_simps, trBDH_lens.2.2])
      (by rw [skipTr_zero _ _ _ _ _ _ rfl]; rfl)
  exact reach_of_runs hruns (messageDecrypt_reachable r5 (by
    dsimp only [trBDH5, trBDH4, invertTr, trBDH3, breakDHTr, trBDH2, trBDH1, exposeRkTr]
    dy_cur_non_st t6_cur_36))

theorem trBDH_msgKey : (mkTestTracePredicates trBDH).MessageKey mkBDH :=
  ⟨dhPk ikA, stBDH'.sessionInfo "alice", .receiver, 0, 3, 36, 49,
    eventLoggedAt_of_at? (by dsimp only [trBDH]; dy_at [trBDH_lens.2.2])⟩

theorem trBDH_knows_mkBDH : mkBDH.AttackerKnows trBDH :=
  ak_seed (ak_chain_ck (ak_net (at?_mono (Trace.le_trans _ _ _ trBDH_les.1 trBDH_les.2.2.2.2.2) trBDH1_rk_at))
    (ak_net (at?_mono (Trace.le_trans _ _ _ trBDH_les.2.1 trBDH_les.2.2.2.2.2) trBDH2_pk_at))
    (ak_net (at?_mono trBDH_les.2.2.2.2.2 trBDH4_sk_at)))

theorem trBDH_honestDH_dhsA : (mkTestTracePredicates trBDH).HonestDH dhsA :=
  .inr ⟨"alice", stA0, 30, at?_mono (Trace.le_trans _ _ _ t5_le_t6
    (Trace.le_trans _ _ _ trBDH_les.2.2.2.1 trBDH_les.2.2.2.2.1)) t5_stA0_at, rfl⟩

private theorem evIdx_trBDH_pq (p : PQXDHEvent → Bool) (bA bD : Bool)
    (h1 : ∀ u k v b, p (.IdentityRegistered u k v b) = false := by intros; rfl)
    (h2 : ∀ u k, p (.SignedPrekeyPublished u k) = false := by intros; rfl)
    (h3 : ∀ u k, p (.PQPrekeyPublished u k) = false := by intros; rfl)
    (hA : ∀ a b c d e f g h i j, p (.AliceDone a b c d e f g h i j) = bA := by intros; rfl)
    (hD : p .BrokenDH = bD := by rfl) :
    evIdx trBDH p = (if bA then [27] else []) ++ (if bD then [41] else []) := by
  change evIdxOf PQXDHEvent _ _ = _
  dsimp only [trBDH, trBDH5, trBDH4, invertTr, trBDH3, breakDHTr]; dy_ev_peel
  rw [evIdxOf_append_ev, hD]; dsimp only [trBDH2, trBDH1, exposeRkTr]; dy_ev_peel
  dsimp only [t6]; rw [evIdxOf_encTr_pq]; dsimp only [t5, aliceTr, aliceTrOpt]; dy_ev_peel
  rw [evIdxOf_append_ev, hA]; dy_ev_peel
  rw [show evIdxOf PQXDHEvent t4 p = [] from evIdx_t4_false p h1 h2 h3]
  simp only [dylean_trace_simps, t4_length]; cases bA <;> cases bD <;> rfl

theorem trBDH_not_handshakeExcusedAt {j : Nat} : ¬ HandshakeWasCompromisedAt trBDH j := by
  have hA : evIdx trBDH isAliceDoneAny = [27] := evIdx_trBDH_pq isAliceDoneAny true false
  have hB : evIdx trBDH isAnyBobDone = [] := evIdx_trBDH_pq isAnyBobDone false false
  have hBrk : evIdx trBDH isBrokenDH = [41] := evIdx_trBDH_pq isBrokenDH false true
  have hAt : trBDH.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB)
      (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 27 :=
    eventLoggedAt_mono (Trace.le_trans _ _ _ t5_le_t6
      (Trace.le_trans _ _ _ trBDH_les.2.2.2.1 trBDH_les.2.2.2.2.1)) t5_aliceDone_at
  rintro (⟨a, b, ikA', ikB', spk', pqpk', opk', ek', ct', keys', hj, hexc⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, hj, _⟩)
  · obtain ⟨rfl, _⟩ := handshakeKeysAt_of_aliceSingleton hA hB hAt
      ⟨a, b, ikA', ikB', spk', pqpk', opk', .inl ⟨ek', ct', hj⟩⟩
    rcases hexc with ⟨k, hk, _⟩ | ⟨k, hk, hlt | hpq | hkem⟩
    · exact not_logged (evIdx_trBDH_pq isCompIK false false) (e := .CompromisedIK b ikB') rfl ⟨k, hk⟩
    · exact not_loggedBefore_of_singleton hBrk (e := .BrokenDH) rfl (by decide) ⟨k, hk, hlt⟩
    · exact not_logged (evIdx_trBDH_pq isCompPQ false false) (e := .CompromisedPQSPK b pqpk') rfl hpq
    · exact not_logged (evIdx_trBDH_pq isBrokenKEM false false) (e := .BrokenKEM) rfl hkem
  · exact not_logged hB (e := .BobDone ..) rfl ⟨j, hj⟩

private theorem evIdx_trBDH_tr (p : TREvent → Bool) (bR bH : Bool)
    (hI : ∀ a b c d, p (.InitSession a b c d) = false := by intros; rfl)
    (hS : ∀ a b c d e, p (.Sent a b c d e) = false := by intros; rfl)
    (hMs : ∀ a c d e f g, p (.MessageKey a .sender c d e f g) = false := by intros; rfl)
    (hD : ∀ a b c d, p (.DHRatchet a b c d) = false := by intros; rfl)
    (hR : ∀ a b c d e, p (.Received a b c d e) = false := by intros; rfl)
    (hMr : ∀ a c d e f g, p (.MessageKey a .receiver c d e f g) = false := by intros; rfl)
    (hRk : p (.ExposedRK (stA1.sessionInfo "alice") stA1.rk stA1.rIdx) = bR := by rfl)
    (hHd : p (.HonestDH (stBDH'.sessionInfo "alice") dhsBDH 1) = bH := by rfl) :
    trEvIdx trBDH p = (if bR then [38] else []) ++ (if bH then [47] else []) := by
  change evIdxOf TREvent _ _ = _; dsimp only [trBDH]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ (hMr _ _ _ _ _ _), evIdxOf_append_ev_false _ _ _ (hR _ _ _ _ _),
    evIdxOf_append_ev, hHd, evIdxOf_append_ev_false _ _ _ (hD _ _ _ _)]
  dy_ev_peel
  dsimp only [trBDH5, trBDH4, invertTr, trBDH3, breakDHTr, trBDH2, trBDH1, exposeRkTr]; dy_ev_peel
  rw [evIdxOf_append_ev, hRk]; dsimp only [t6]
  rw [evIdxOf_encTr_tr_false _ _ _ _ _ _ hS hMs, evIdxOf_t5_tr _ hI]
  simp only [dylean_trace_simps, t5_length]; cases bR <;> cases bH <;> rfl

theorem trBDH_nonRk_indices : trEvIdx trBDH isNonRkExposure = [] :=
  evIdx_trBDH_tr isNonRkExposure false false

private theorem trEvIdx_singleton_eq {tr : ExecTrace} {p : TREvent → Bool} {i : Nat}
    {ev ev₀ : TREvent} (h : tr.EventLogged ev) (hp : p ev = true)
    (hidx : trEvIdx tr p = [i]) (hat : tr.at? i = some (EvT ev₀)) : ev = ev₀ := by
  rcases h with ⟨j, hj⟩
  have hm := mem_trEvIdx hj (p := p) hp
  rw [hidx, List.mem_singleton] at hm; subst hm
  rw [DY.Trace.EventLoggedAt_eq_1, hat] at hj; cases hj; rfl

theorem trBDH_exposedRK_eq {s : SessionInfo} {k : Bytes} {r : Nat}
    (h : trBDH.EventLogged (TREvent.ExposedRK s k r)) : k = stA0.rk := by
  have heq := trEvIdx_singleton_eq h (p := fun | .ExposedRK .. => true | _ => false) rfl
    (evIdx_trBDH_tr _ true false) (at?_mono (Trace.le_trans _ _ _ trBDH_les.1 trBDH_les.2.2.2.2.2)
      (expose_ev_at t6 _ _ (by rw [t6_length])))
  cases heq; rfl

theorem trBDH_honestDHEv_eq {s : SessionInfo} {d : Bytes} {r : Nat}
    (h : trBDH.EventLogged (TREvent.HonestDH s d r)) : d = dhsBDH := by
  have heq := trEvIdx_singleton_eq h (p := fun | .HonestDH .. => true | _ => false) rfl
    (evIdx_trBDH_tr _ false true) (ev₀ := .HonestDH (stBDH'.sessionInfo "alice") dhsBDH 1)
    (by dsimp only [trBDH]; dy_at [trBDH_lens.2.2])
  cases heq; rfl

/-! ## Unified Reachable-Trace Invariants for DH Ratchet Secrets and Key Shapes -/

private inductive ValidRoot : Bytes → Prop
  | pqxdh (ikm : Bytes) : ValidRoot (pqxdhKdf ikm).rk
  | step {rk : Bytes} (pk sk : Bytes) : ValidRoot rk → ValidRoot (createChain rk pk sk).1

private inductive ValidChainRoot : Bytes → Prop
  | pqxdh (ikm : Bytes) : ValidChainRoot (pqxdhKdf ikm).ck
  | chain {rk : Bytes} (pk sk : Bytes) : ValidRoot rk → ValidChainRoot (createChain rk pk sk).2

private def ValidChain (ck : Bytes) : Prop := ∃ ck₀ n, ValidChainRoot ck₀ ∧ ck = chainKeyAt ck₀ n
private def ValidSeed (mk : Bytes) : Prop := ∃ ck, ValidChain ck ∧ mk = (kdfCk ck).2
private def IsRkShape (rk : Bytes) : Prop := ∃ r₀ p₀ s₀, rk = (createChain r₀ p₀ s₀).1
private def IsCksShape (ck : Bytes) : Prop :=
  (∃ r₀ p₀ s₀, ck = (createChain r₀ p₀ s₀).2) ∨ ∃ ck₀, ck = (kdfCk ck₀).1

private theorem ValidRoot.saltDepth_ge_two {r : Bytes} (h : ValidRoot r) : 2 ≤ saltDepth r := by
  cases h <;> simp
private theorem ValidRoot.of_createChain_fst {rk pk sk : Bytes}
    (h : ValidRoot (createChain rk pk sk).1) : ValidRoot rk := by
  generalize heq : (createChain rk pk sk).1 = x at h
  cases h with
  | pqxdh ikm => exact False.elim (pqxdhKdf_rk_ne_createChain_fst ikm rk pk sk heq.symm)
  | step _ _ hrk => exact createChain_fst_inj heq.symm ▸ hrk
private theorem ValidRoot.of_rootDescends {a b : Bytes} (hd : RootDescends a b)
    (hb : ValidRoot b) : ValidRoot a := by
  induction hd with | refl => exact hb | step _ ih => exact ih (ValidRoot.of_createChain_fst hb)
private theorem ValidChainRoot.isChainRoot {ck₀ : Bytes} (h : ValidChainRoot ck₀) : IsChainRoot ck₀ := by
  cases h with
  | pqxdh ikm => exact isChainRoot_pqxdhKdf_ck ikm
  | chain _ _ _ => exact isChainRoot_createChain_snd _ _ _
private theorem ValidChainRoot.saltDepth_ge_two {ck₀ : Bytes} (h : ValidChainRoot ck₀) :
    2 ≤ saltDepth ck₀ := by cases h <;> simp
private theorem ValidChain.of_root {ck₀ : Bytes} (h : ValidChainRoot ck₀) : ValidChain ck₀ := ⟨ck₀, 0, h, rfl⟩
private theorem ValidChain.kdfCk_fst {ck : Bytes} (h : ValidChain ck) : ValidChain (kdfCk ck).1 :=
  let ⟨ck₀, n, h₀, he⟩ := h; ⟨ck₀, n + 1, h₀, he ▸ (chainKeyAt_succ_eq_kdfCk_fst ck₀ n).symm⟩
private theorem ValidChain.chainKeyAt {ck : Bytes} (h : ValidChain ck) (m : Nat) :
    ValidChain (chainKeyAt ck m) :=
  let ⟨ck₀, n, h₀, he⟩ := h; ⟨ck₀, n + m, h₀, he ▸ (chainKeyAt_add ck₀ n m).symm⟩

private theorem not_excused_of_validSeed_of_saltDepth_zero {mk d : Bytes} (hmk : ValidSeed mk)
    (hd : saltDepth d = 0) :
    mk ≠ d ∧ ¬ DerivesMsgKey d mk ∧ ∀ ck, ¬ (DerivesChain d ck ∧ DerivesMsgKey ck mk) := by
  rcases hmk with ⟨ck_m, ⟨ck₀, n, hroot, rfl⟩, rfl⟩
  refine ⟨fun heq => by
      have hsd := congrArg saltDepth heq
      simp only [saltDepth_kdfCk_snd, saltDepth_chainKeyAt, hd] at hsd; omega,
    fun ⟨_, heq⟩ => not_chainKeyAt_eq_of_root hroot.isChainRoot
      (by have := hroot.saltDepth_ge_two; omega) (kdfCk_snd_inj heq), ?_⟩
  rintro ck ⟨⟨rk', pk, sk, hdesc, rfl⟩, ⟨_, heq⟩⟩
  have hck₀ := (chainKeyAt_root_inj hroot.isChainRoot (isChainRoot_createChain_snd rk' pk sk)
    (kdfCk_snd_inj heq)).1
  cases hroot with
  | pqxdh ikm => exact pqxdhKdf_ck_ne_createChain_snd ikm rk' pk sk hck₀
  | chain _ _ hrk₀ =>
    have := (ValidRoot.of_rootDescends hdesc ((createChain_snd_inj hck₀) ▸ hrk₀)).saltDepth_ge_two; omega

private abbrev TRStEntry : Type :=
  PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)
private abbrev TRStateStoredAt (p : Participant) (st : TRState) (i : Nat) (tr : ExecTrace) : Prop :=
  (tr.at? i : Option TRStEntry) = some (StT p st)

private structure StoredValid (st : TRState) : Prop where
  rkValid : ValidRoot st.rk
  cksValid : ValidChain st.cks
  recvValid : ∀ c ∈ st.recv, ValidChain c.chainKey
  dhsZero : saltDepth st.dhs = 0
  rkStep : IsRkShape st.rk
  cksStep : IsCksShape st.cks

private structure ShapeInv (tr : ExecTrace) : Prop where
  handshakeKdf : ∀ j keys, HandshakeKeysAt tr j keys → ∃ ikm, keys = pqxdhKdf ikm
  storedOK : ∀ p st j, TRStateStoredAt p st j tr → StoredValid st
  exposedRK : ∀ s rk r, tr.EventLogged (TREvent.ExposedRK s rk r) → IsRkShape rk
  exposedCKs : ∀ s ck n r, tr.EventLogged (TREvent.ExposedCKs s ck n r) → IsCksShape ck
  exposedDHsZero : ∀ s d r, tr.EventLogged (TREvent.ExposedDHs s d r) → saltDepth d = 0
  honestDHZero : ∀ s d r, tr.EventLogged (TREvent.HonestDH s d r) → saltDepth d = 0
  skippedSeedValid : ∀ s pk n seed r src, tr.EventLogged (TREvent.SkippedKeyStored s pk n seed r src) → ValidSeed seed
  msgKeySeedValid : ∀ s dir seed pq n r p, tr.EventLogged (TREvent.MessageKey s dir seed pq n r p) → ValidSeed seed

private def HonestDHInvOpt (exc : Option Bytes) (tr : ExecTrace) : Prop :=
  ∀ s d r, tr.EventLogged (TREvent.HonestDH s d r) →
    exc = some d ∨ ∃ p st j, TRStateStoredAt p st j tr ∧ st.dhs = d

private abbrev CompInvOpt (exc : Option Bytes) (tr : ExecTrace) : Prop := HonestDHInvOpt exc tr ∧ ShapeInv tr
private abbrev CompInv : ExecTrace → Prop := CompInvOpt none

private theorem not_eventLogged_nil {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    (ev : Ev) : ¬ Trace.nil.EventLogged ev :=
  fun ⟨i, hi⟩ => DY.Trace.nil_length_not_lt i (Trace.EventLoggedAt_implies_i_le_length ev i _ hi)

private theorem CompInv.nil : CompInv Trace.nil :=
  ⟨fun _ _ _ h => (not_eventLogged_nil _ h).elim,
   ⟨fun _ _ h => by rcases h with ⟨_, _, _, _, _, _, _, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;> exact (not_eventLogged_nil _ ⟨_, h⟩).elim,
    fun _ _ j h => by
      have hj := Trace.at?_eq_some_implies_length_le (α := ExecTrace.Entry) (EntryT := TRStEntry) Trace.nil j
      rw [h] at hj; exact (DY.Trace.nil_length_not_lt j hj).elim,
    fun _ _ _ h => (not_eventLogged_nil _ h).elim, fun _ _ _ _ h => (not_eventLogged_nil _ h).elim,
    fun _ _ _ h => (not_eventLogged_nil _ h).elim, fun _ _ _ h => (not_eventLogged_nil _ h).elim,
    fun _ _ _ _ _ _ h => (not_eventLogged_nil _ h).elim, fun _ _ _ _ _ _ _ h => (not_eventLogged_nil _ h).elim⟩⟩

private theorem ShapeInv.append_non_tr {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (htr : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    (hhk : ∀ j k, HandshakeKeysAt (tr.append e) j k → ∃ ikm, k = pqxdhKdf ikm)
    (hst : ∀ p st j, TRStateStoredAt p st j (tr.append e) → StoredValid st)
    (h : ShapeInv tr) : ShapeInv (tr.append e) :=
  ⟨hhk, hst,
   fun s rk r he => h.exposedRK s rk r (eventLogged_append_other htr he),
   fun s ck n r he => h.exposedCKs s ck n r (eventLogged_append_other htr he),
   fun s d r he => h.exposedDHsZero s d r (eventLogged_append_other htr he),
   fun s d r he => h.honestDHZero s d r (eventLogged_append_other htr he),
   fun s pk n seed r src he => h.skippedSeedValid s pk n seed r src (eventLogged_append_other htr he),
   fun s dir seed pq n r p he => h.msgKeySeedValid s dir seed pq n r p (eventLogged_append_other htr he)⟩

private theorem HonestDHInvOpt.append_non_tr {E : Type} [ExecTraceTypes.Has E] {exc : Option Bytes}
    {tr : ExecTrace} {e : E}
    (htr : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    (h : HonestDHInvOpt exc tr) : HonestDHInvOpt exc (tr.append e) := fun s d r hev =>
  (h s d r (eventLogged_append_other htr hev)).elim .inl
    (fun ⟨p, st, j, hs, hd⟩ => .inr ⟨p, st, j, at?_mono (Trace.append_le _ _) hs, hd⟩)

private theorem CompInvOpt.append_other {E : Type} [ExecTraceTypes.Has E] {exc : Option Bytes}
    {tr : ExecTrace} {e : E}
    (hpq : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHEntry) = none)
    (htr : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    (hst : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none)
    (h : CompInvOpt exc tr) : CompInvOpt exc (tr.append e) :=
  ⟨h.1.append_non_tr htr, h.2.append_non_tr htr
    (fun j k hk => h.2.handshakeKdf j k (handshakeKeysAt_append_other hpq hk))
    (fun p st j hs => h.2.storedOK p st j (trStateStoredAt_append_other hst hs))⟩

private theorem CompInvOpt.append_pqx {exc : Option Bytes} {tr : ExecTrace} {ev : PQXDHEvent}
    (hd : ∀ j k, HandshakeKeysAt (tr.append (EvP ev)) j k → HandshakeKeysAt tr j k ∨ ∃ ikm, k = pqxdhKdf ikm)
    (h : CompInvOpt exc tr) : CompInvOpt exc (tr.append (EvP ev)) :=
  ⟨h.1.append_non_tr rfl, h.2.append_non_tr rfl
    (fun j k hk => (hd j k hk).elim (h.2.handshakeKdf j k) id)
    (fun p st j hs => h.2.storedOK p st j (trStateStoredAt_append_other rfl hs))⟩

private theorem ShapeInv.append_trEv {tr : ExecTrace} {ev : TREvent}
    (hrk : ∀ s rk r, ev = .ExposedRK s rk r → IsRkShape rk := by intros; cases ‹_›)
    (hcks : ∀ s ck n r, ev = .ExposedCKs s ck n r → IsCksShape ck := by intros; cases ‹_›)
    (hdhs : ∀ s d r, ev = .ExposedDHs s d r → saltDepth d = 0 := by intros; cases ‹_›)
    (hhdh : ∀ s d r, ev = .HonestDH s d r → saltDepth d = 0 := by intros; cases ‹_›)
    (hskip : ∀ s pk n seed r src, ev = .SkippedKeyStored s pk n seed r src → ValidSeed seed := by intros; cases ‹_›)
    (hmk : ∀ s dir seed pq n r p, ev = .MessageKey s dir seed pq n r p → ValidSeed seed := by intros; cases ‹_›)
    (h : ShapeInv tr) : ShapeInv (tr.append (EvT ev)) :=
  ⟨fun j k hk => h.handshakeKdf j k (handshakeKeysAt_append_other rfl hk),
   fun p st j hs => h.storedOK p st j (trStateStoredAt_append_other rfl hs),
   fun s rk r he => (eventLogged_append_ev he).elim (h.exposedRK s rk r) (hrk s rk r),
   fun s ck n r he => (eventLogged_append_ev he).elim (h.exposedCKs s ck n r) (hcks s ck n r),
   fun s d r he => (eventLogged_append_ev he).elim (h.exposedDHsZero s d r) (hdhs s d r),
   fun s d r he => (eventLogged_append_ev he).elim (h.honestDHZero s d r) (hhdh s d r),
   fun s pk n seed r src he => (eventLogged_append_ev he).elim (h.skippedSeedValid s pk n seed r src)
     (hskip s pk n seed r src),
   fun s dir seed pq n r p he => (eventLogged_append_ev he).elim (h.msgKeySeedValid s dir seed pq n r p)
     (hmk s dir seed pq n r p)⟩

private theorem CompInvOpt.append_tr_nonHonestDH {exc : Option Bytes} {tr : ExecTrace}
    {ev : TREvent} (hsh : ShapeInv (tr.append (EvT ev)))
    (hne : ∀ s d r, ev ≠ .HonestDH s d r := by intro _ _ _ h; cases h)
    (h : CompInvOpt exc tr) : CompInvOpt exc (tr.append (EvT ev)) :=
  ⟨fun s d r hev => (eventLogged_append_ev hev).elim
    (fun hev => (h.1 s d r hev).elim .inl
      (fun ⟨p, st, j, hs, hd⟩ => .inr ⟨p, st, j, at?_mono (Trace.append_le _ _) hs, hd⟩))
    (fun heq => absurd heq (hne s d r)), hsh⟩

private theorem CompInvOpt.resolve_storeTR {exc : Option Bytes} {tr : ExecTrace} {p₀ : Participant}
    {st₀ : TRState} (hst₀ : StoredValid st₀) (hexc : ∀ d, exc = some d → st₀.dhs = d)
    (h : CompInvOpt exc tr) : CompInv (tr.append (StT p₀ st₀)) :=
  ⟨fun s d r hev => (h.1 s d r (eventLogged_append_other rfl hev)).elim
    (fun hdeq => .inr ⟨p₀, st₀, tr.length, at?_append_at tr (StT p₀ st₀) rfl, hexc d hdeq⟩)
    (fun ⟨p, st, j, hs, hd⟩ => .inr ⟨p, st, j, at?_mono (Trace.append_le _ _) hs, hd⟩),
   h.2.append_non_tr rfl (fun j k hk => h.2.handshakeKdf j k (handshakeKeysAt_append_other rfl hk))
    (fun p st j hs => (trStateStoredAt_append_same hs).elim
      (fun ⟨_, hs⟩ => h.2.storedOK p st j hs) (fun ⟨_, _, rfl⟩ => hst₀))⟩

private def isShapeInertTR : TREvent → Bool
  | .ExposedRK .. | .ExposedCKs .. | .ExposedDHs .. | .HonestDH ..
  | .SkippedKeyStored .. | .MessageKey .. => false
  | _ => true

private theorem preservesOpt_logTR_inert (exc : Option Bytes) (ev : TREvent)
    (hi : isShapeInertTR ev = true := by rfl) :
    Preserves (CompInvOpt exc) (ProtocolEvent.logEvent ev) :=
  Preserves.logEvent fun _ h => h.append_tr_nonHonestDH
    (h.2.append_trEv (by intros; subst ‹_›; cases hi) (by intros; subst ‹_›; cases hi)
      (by intros; subst ‹_›; cases hi) (by intros; subst ‹_›; cases hi)
      (by intros; subst ‹_›; cases hi) (by intros; subst ‹_›; cases hi))
    (by intro _ _ _ heq; subst heq; cases hi)

private theorem preservesWith_genRand_sd (n : Nat) :
    PreservesWith CompInv (fun b : Bytes => saltDepth b = 0) (Random.genRand n) := fun tr hInv => by
  simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]
  exact ⟨hInv.append_other rfl rfl rfl, fun b hb => by cases hb; exact saltDepth_rnd tr.length n⟩

private theorem preservesOpt_logSkippedKeys (exc : Option Bytes) (s : SessionInfo) (pk : Bytes)
    (rIdx src : Nat) : ∀ (ck : Bytes) (n : UInt32) (k : Nat),
    ValidChain ck → Preserves (CompInvOpt exc) (logSkippedKeys s pk rIdx src ck n k)
  | _, _, 0, _ => Preserves.pure ()
  | ck, n, k + 1, hck =>
    Preserves.bind (Preserves.logEvent fun _ h => h.append_tr_nonHonestDH
      (h.2.append_trEv (hskip := fun _ _ _ _ _ _ he => by cases he; exact ⟨ck, hck, rfl⟩)))
      fun _ => preservesOpt_logSkippedKeys exc s pk rIdx src (kdfCk ck).1 (n + 1) k hck.kdfCk_fst

private theorem resolve_logMessageKeyAndStore (exc : Option Bytes) (me : Participant)
    (s : SessionInfo) (dir : KeyDir) (seed pqSalt : Bytes) (n : UInt32) (rIdx par : Nat)
    (st : TRState) (hseed : ValidSeed seed) (hst : StoredValid st)
    (hexc : ∀ d, exc = some d → st.dhs = d) (tr : ExecTrace) (hInv : CompInvOpt exc tr) :
    CompInv ((logMessageKeyAndStore me s dir seed pqSalt n rIdx par st).run tr).2.val := by
  unfold DY.Libsignal.TripleRatchet.logMessageKeyAndStore
  simp only [Traceful.run_bind, logEvent_fst, logEvent_snd,
    DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, Traceful.run_mk]
  exact (hInv.append_tr_nonHonestDH
    (hInv.2.append_trEv (hmk := fun _ _ _ _ _ _ _ he => by cases he; exact hseed))).resolve_storeTR hst hexc

private theorem enter_honestDH (s₀ : SessionInfo) (d₀ : Bytes) (r₀ : Nat) (hd₀ : saltDepth d₀ = 0)
    (tr : ExecTrace) (hInv : CompInv tr) :
    CompInvOpt (some d₀) ((ProtocolEvent.logEvent (TREvent.HonestDH s₀ d₀ r₀)).run tr).2.val := by
  rw [logEvent_snd]
  exact ⟨fun s d r hev => (eventLogged_append_ev hev).elim
    (fun hev => (hInv.1 s d r hev).elim (fun h => nomatch h)
      (fun ⟨p, st, j, hs, hd⟩ => .inr ⟨p, st, j, at?_mono (Trace.append_le _ _) hs, hd⟩))
    (fun heq => by injection heq with _ hd _; exact .inl (congrArg some hd)),
    hInv.2.append_trEv (hhdh := fun _ _ _ he => by cases he; exact hd₀)⟩

private theorem preservesWith_getLocalState_tr (me : Participant) (stH : Nat) :
    PreservesWith CompInv StoredValid
      (PersistentLocalState.getLocalState me stH : Traceful TRState) := fun tr hInv => by
  rw [getLocalState_tr_fst, getLocalState_tr_snd]; refine ⟨hInv, fun st h => ?_⟩
  rcases he : (tr.at? stH : Option TRStEntry) with _ | ⟨⟨p, st'⟩⟩ <;> rw [he] at h
  · nomatch h
  · dsimp only at h; split at h
    · next hp => subst hp; cases h; exact hInv.2.storedOK p st stH he
    · nomatch h

private theorem preservesWith_getEntry_trEv (h : Nat) :
    PreservesWith CompInv (fun e : TREntry =>
      ∀ s pk n seed r src, e.ev = .SkippedKeyStored s pk n seed r src → ValidSeed seed)
      (DY.getEntry h : Traceful TREntry) := fun tr hInv => by
  simp only [DY.getEntry_eq_1, Traceful.run_mk]
  exact ⟨hInv, fun e he s pk n seed r src hev =>
    hInv.2.skippedSeedValid s pk n seed r src ⟨h, hev ▸ eventLoggedAt_of_at? he⟩⟩

local macro "dy_inline" h:term : tactic =>
  `(tactic| simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [$h:term])

private theorem preservesWith_ensureReceiverChain (st₀ : TRState) (theirPk : Bytes)
    (h₀ : StoredValid st₀ ∨ (ValidRoot st₀.rk ∧ st₀.recv = [])) :
    PreservesWith CompInv (fun p : TRState × RecvChain × Bool =>
      StoredValid p.1 ∧ ValidChain p.2.1.chainKey) (ensureReceiverChain st₀ theirPk) := by
  dy_inline DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor
  rcases hrec : recvChainFor st₀.toDRState theirPk with _ | ⟨c, _ | _⟩ <;> dsimp only
  · exact PreservesWith.failure
  · unfold DY.Libsignal.TripleRatchet.recvChainFor at hrec
    rcases hfind : findRecvChain st₀.recv theirPk with _ | c_found
    · rw [hfind] at hrec
      by_cases hlo : x25519LowOrder theirPk = true <;> simp only [hlo] at hrec <;> nomatch hrec
    · rw [hfind] at hrec; injection hrec with hp; injection hp with hc _; subst hc
      have hmem := List.mem_of_find?_eq_some hfind
      rcases h₀ with hst₀ | ⟨_, hnil⟩
      · exact PreservesWith.pure (st₀, c_found, false) ⟨hst₀, hst₀.recvValid c_found hmem⟩
      · rw [hnil] at hmem; nomatch hmem
  · have hbase : ValidRoot st₀.rk ∧ ∀ x ∈ st₀.recv, ValidChain x.chainKey :=
      h₀.elim (fun h => ⟨h.rkValid, h.recvValid⟩)
        (fun ⟨hrk, hnil⟩ => ⟨hrk, fun _ hx => by rw [hnil] at hx; nomatch hx⟩)
    refine PreservesWith.bind (P := fun p : TRState × RecvChain => StoredValid p.1 ∧ ValidChain p.2.chainKey)
      ?_ fun ⟨st, c'⟩ hp => PreservesWith.pure (st, c', true) hp
    dy_inline DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard
    refine PreservesWith.bind_preserves (Preserves.guardP _) fun _ =>
      PreservesWith.bind (preservesWith_genRand_sd 32) fun dhs hdhs => ?_
    have hrk1 := ValidRoot.step theirPk st₀.dhs hbase.1
    have hckr := ValidChain.of_root (ValidChainRoot.chain theirPk st₀.dhs hbase.1)
    exact PreservesWith.pure _ ⟨⟨ValidRoot.step theirPk dhs hrk1,
      ValidChain.of_root (ValidChainRoot.chain theirPk dhs hrk1),
      fun y hy => (List.mem_append.mp (List.mem_of_mem_drop hy)).elim (hbase.2 y)
        (fun h => by rw [List.mem_singleton] at h; exact h ▸ hckr),
      hdhs, ⟨_, _, _, rfl⟩, .inl ⟨_, _, _, rfl⟩⟩, hckr⟩

private theorem consumeMessageKey_valid {c c' : RecvChain} {counter : UInt32} {seed : Bytes}
    (hc : ValidChain c.chainKey) (h : consumeMessageKey c counter = some (seed, c')) :
    ValidSeed seed ∧ ValidChain c'.chainKey := by
  unfold DY.Libsignal.TripleRatchet.consumeMessageKey at h
  split at h; · nomatch h
  split at h; · nomatch h
  split at h; · nomatch h
  injection h with hp; injection hp with hseed hc'
  have hck := hc.chainKeyAt (counter.toNat - c.index.toNat)
  exact ⟨hseed ▸ ⟨_, hck, rfl⟩, hc' ▸ hck.kdfCk_fst⟩

private theorem setRecvChain_valid {recv : List RecvChain} {c : RecvChain}
    (hrecv : ∀ x ∈ recv, ValidChain x.chainKey) (hc : ValidChain c.chainKey) :
    ∀ y ∈ setRecvChain recv c, ValidChain y.chainKey := fun y hy => by
  rcases List.mem_map.mp (by rw [setRecvChain] at hy; exact hy) with ⟨x, hx, rfl⟩
  split; exact hc; exact hrecv x hx

private theorem bind_trans {Inv₁ Inv₂ Inv₃ : ExecTrace → Prop} {α β : Type} {x : Traceful α}
    {f : α → Traceful β} (hx : ∀ tr, Inv₁ tr → (x.run tr).1.isSome = true ∧ Inv₂ (x.run tr).2.val)
    (hf : ∀ a tr, Inv₂ tr → Inv₃ ((f a).run tr).2.val) :
    ∀ tr, Inv₁ tr → Inv₃ ((x >>= f).run tr).2.val := fun tr hInv => by
  rw [Traceful.run_bind]; obtain ⟨hs, hm⟩ := hx tr hInv; rcases h : x.run tr with ⟨_ | a, trMid, _⟩
  · rw [h] at hs; cases hs
  · rw [h] at hm; exact hf a trMid hm

private theorem preserves_recvTail (exc : Option Bytes) (me : Participant) (st : TRState)
    (msg : TRSignalMsg) (c : RecvChain) (hc : ValidChain c.chainKey) (par skipped : Nat)
    (seed pqSalt m : Bytes) (hseed : ValidSeed seed) (st' : TRState) (hst' : StoredValid st')
    (hexc : ∀ d, exc = some d → st'.dhs = d) (tr : ExecTrace) (hInv : CompInvOpt exc tr) :
    CompInv ((do
      logSkippedKeys (st.sessionInfo me) msg.ratchetKey c.rIdx par c.chainKey c.index skipped
      ProtocolEvent.logEvent (TREvent.Received me st.peer msg.ratchetKey msg.counter m)
      logMessageKeyAndStore me (st.sessionInfo me) .receiver seed pqSalt msg.counter c.rIdx par st').run tr).2.val :=
  (bind_trans (fun tr h => ⟨logSkippedKeys_isSome _ _ _ _ _ _ _ tr,
      preservesOpt_logSkippedKeys exc _ _ _ _ _ _ _ hc tr h⟩) fun _ =>
    bind_trans (fun tr h => ⟨by rw [logEvent_fst]; rfl, preservesOpt_logTR_inert exc _ rfl tr h⟩) fun _ =>
    resolve_logMessageKeyAndStore exc me _ .receiver _ _ _ _ _ st' hseed hst' hexc) tr hInv

private theorem preserves_ratchetLog (me : Participant) (st : TRState) (hst : StoredValid st)
    (msg : TRSignalMsg) (ratcheted : Bool) {α : Type} (k : Traceful α)
    (hk : ∀ exc, (∀ d, exc = some d → st.dhs = d) → ∀ tr, CompInvOpt exc tr → CompInv (k.run tr).2.val) :
    Preserves CompInv (do
      if ratcheted then
        ProtocolEvent.logEvent (TREvent.DHRatchet me st.peer msg.ratchetKey (DiffieHellman.dhPk st.dhs))
        ProtocolEvent.logEvent (TREvent.HonestDH (st.sessionInfo me) st.dhs (st.rIdx - 2))
      k) := by
  cases ratcheted <;> dsimp only
  · exact hk none (fun _ h => nomatch h)
  · exact Preserves.bind (preservesOpt_logTR_inert none _) fun _ =>
      bind_trans (fun tr h => ⟨by rw [logEvent_fst]; rfl, enter_honestDH _ st.dhs _ hst.dhsZero tr h⟩) fun _ =>
      hk (some st.dhs) (fun _ h => by cases h; rfl)

private theorem compInv_reachable {tr : ExecTrace} (hReach : tr.Reachable reachability) : CompInv tr :=
  have hSend : ∀ m, Preserves CompInv (Network.sendMessage m) :=
    Preserves.sendMessage (fun _ _ h => h.append_other rfl rfl rfl)
  have hPqxNon : ∀ ev, NonDonePQX ev → Preserves CompInv (ProtocolEvent.logEvent ev) := fun _ hne =>
    Preserves.logEvent fun _ h => h.append_pqx fun _ _ hk => .inl (handshakeKeysAt_append_nonDone hne hk)
  reachable_ind_standard CompInv.nil
    (fun n => Preserves.genRand (fun _ _ h => h.append_other rfl rfl rfl) n) hSend hPqxNon
    (fun _ _ => Preserves.storeLocalState_pq fun _ h => h.append_other rfl rfl rfl)
    (fun _ _ _ => preservesOpt_logTR_inert none _) (fun _ _ _ _ => preservesOpt_logTR_inert none _)
    (fun a b idStateIdx regIdxB bh => by
      dy_inline DY.Libsignal.Composed.aliceStart_eq_inline
      refine Preserves.bind_with
        (preservesWith_aliceHandshake (fun _ _ h => h.append_other rfl rfl rfl) a b idStateIdx regIdxB bh)
        fun o ⟨ikm, hkeys⟩ => Preserves.bind_with (preservesWith_genRand_sd 32) fun dhsA hdhsA =>
        Preserves.bind (hSend _) fun _ => Preserves.bind (hSend _) fun _ =>
        Preserves.bind Preserves.traceLength fun _ => Preserves.bind ?_ fun _ =>
        Preserves.bind (preservesOpt_logTR_inert none _) fun _ =>
        Preserves.bind (Preserves.logEvent fun _ h => h.append_other rfl rfl rfl) fun _ =>
        Preserves.storeLocalState_tr fun _ h => h.resolve_storeTR
          ⟨ValidRoot.step o.spk dhsA (hkeys ▸ ValidRoot.pqxdh ikm),
           ValidChain.of_root (ValidChainRoot.chain o.spk dhsA (hkeys ▸ ValidRoot.pqxdh ikm)),
           fun c hc => by rw [List.mem_singleton] at hc; subst hc; exact ValidChain.of_root (hkeys ▸ ValidChainRoot.pqxdh ikm),
           hdhsA, ⟨_, _, _, rfl⟩, .inl ⟨_, _, _, rfl⟩⟩ (by rintro _ ⟨⟩)
      exact Preserves.logEvent fun _ h => h.append_pqx fun _ _ hhk => by
        rcases handshakeKeysAt_append_done hhk with
          h' | ⟨_, ⟨_, _, _, _, _, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, _, _, _, he⟩⟩
        · exact .inl h'
        · injection he with _ _ _ _ _ _ _ _ _ hk; exact .inr ⟨ikm, hk ▸ hkeys⟩
        · nomatch he)
    (fun b a kh regIdxA mh pqIdx spqrMsgIdx => by
      dy_inline DY.Libsignal.Composed.bobStart_eq_inline
      refine Preserves.bind_with (preservesWith_bobHandshake b a kh regIdxA mh.ek mh.ct)
        fun o ⟨ikm, hkeys⟩ => Preserves.bind (Preserves.receiveSignalMsg mh.msg) fun msg =>
        Preserves.bind_with (preservesWith_ensureReceiverChain _ msg.ratchetKey
          (.inr ⟨hkeys ▸ ValidRoot.pqxdh ikm, rfl⟩)) fun ⟨st, c, ratcheted⟩ ⟨hst, hc⟩ => ?_
      dsimp only; rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩ <;> dsimp only
      · exact Preserves.failure
      · obtain ⟨hseed, hc'⟩ := consumeMessageKey_valid hc hcons
        rcases Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', _⟩ <;> dsimp only
        · exact Preserves.failure
        · refine Preserves.bind (hSend _) fun _ => Preserves.bind (Preserves.receiveMessage _) fun pqSalt =>
            Preserves.bind (Preserves.verifyMacAndDecrypt _ _ _ _) fun m => ?_
          have hDone : ∀ opk, Preserves CompInv (ProtocolEvent.logEvent
              (PQXDHEvent.BobDone b a o.ikB o.ikA o.spk o.pqpk opk o.ek o.ct o.keys)) := fun _ =>
            Preserves.logEvent fun _ h => h.append_pqx fun _ _ hhk => by
              rcases handshakeKeysAt_append_done hhk with
                h' | ⟨_, ⟨_, _, _, _, _, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, _, _, _, he⟩⟩
              · exact .inl h'
              · nomatch he
              · injection he with _ _ _ _ _ _ _ _ _ hk; exact .inr ⟨ikm, hk ▸ hkeys⟩
          have hst' : StoredValid { st with recv := setRecvChain st.recv c', spqr := spqr' } :=
            ⟨hst.rkValid, hst.cksValid, setRecvChain_valid hst.recvValid hc', hst.dhsZero, hst.rkStep, hst.cksStep⟩
          cases o.opk <;> dsimp only
          rotate_left
          refine Preserves.bind (Preserves.requireTracePredicate _) fun _ =>
            Preserves.bind (hPqxNon _ fun _ _ _ _ _ _ _ _ _ _ =>
              And.intro (fun h => by cases h) (fun h => by cases h)) fun _ => ?_
          all_goals
            exact Preserves.bind Preserves.traceLength fun _ => Preserves.bind (hDone _) fun _ =>
              preserves_ratchetLog b st hst msg ratcheted _ fun exc hexc =>
                bind_trans (fun tr h => ⟨by rw [logEvent_fst]; rfl,
                  by rw [logEvent_snd]; exact h.append_other rfl rfl rfl⟩) fun _ =>
                bind_trans (fun tr h => by
                  unfold DY.Libsignal.TripleRatchet.traceLength; simp only [Traceful.run_mk]; exact ⟨rfl, h⟩) fun _ =>
                preserves_recvTail exc b st msg c hc _ _ seed pqSalt m hseed _ hst' hexc)
    (fun me stH coinsLen pqIdx => by
      unfold DY.Libsignal.TripleRatchet.messageEncrypt
      exact Preserves.bind_with (preservesWith_getLocalState_tr me stH) fun st hst =>
        Preserves.bind (Preserves.guardP _) fun _ =>
        Preserves.bind (Preserves.genRand (fun _ _ h => h.append_other rfl rfl rfl) 32) fun _ =>
        Preserves.bind (Preserves.genRand (fun _ _ h => h.append_other rfl rfl rfl) coinsLen) fun _ =>
        Preserves.bind (hSend _) fun _ => Preserves.bind (Preserves.receiveMessage _) fun _ =>
        Preserves.bind (preservesOpt_logTR_inert none _) fun _ =>
        Preserves.bind (resolve_logMessageKeyAndStore none me _ .sender _ _ _ _ _ _
          ⟨_, hst.cksValid, rfl⟩ ⟨hst.rkValid, hst.cksValid.kdfCk_fst, hst.recvValid, hst.dhsZero,
            hst.rkStep, .inr ⟨_, rfl⟩⟩ (fun _ h => nomatch h)) fun _ => hSend _)
    (fun me stH msgH pqIdx spqrMsgIdx => by
      dy_inline DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline
      refine Preserves.bind_with (preservesWith_getLocalState_tr me stH) fun st₀ hst₀ =>
        Preserves.bind (Preserves.receiveSignalMsg msgH) fun msg =>
        Preserves.bind_with (preservesWith_ensureReceiverChain st₀ msg.ratchetKey (.inl hst₀))
          fun ⟨st, c, ratcheted⟩ ⟨hst, hc⟩ => ?_
      dsimp only; rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩ <;> dsimp only
      · exact Preserves.failure
      · obtain ⟨hseed, hc'⟩ := consumeMessageKey_valid hc hcons
        rcases Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', _⟩ <;> dsimp only
        · exact Preserves.failure
        · have hst' : StoredValid { st with recv := setRecvChain st.recv c', spqr := spqr' } :=
            ⟨hst.rkValid, hst.cksValid, setRecvChain_valid hst.recvValid hc', hst.dhsZero, hst.rkStep, hst.cksStep⟩
          exact Preserves.bind (hSend _) fun _ => Preserves.bind (Preserves.receiveMessage _) fun pqSalt =>
            Preserves.bind (Preserves.verifyMacAndDecrypt _ _ _ _) fun m =>
            preserves_ratchetLog me st hst msg ratcheted _ fun exc hexc =>
              preserves_recvTail exc me st msg c hc stH _ seed pqSalt m hseed _ hst' hexc)
    (fun me stH msgH evH pqIdx spqrMsgIdx => by
      unfold DY.Libsignal.TripleRatchet.messageDecryptSkipped
      refine Preserves.bind_with (preservesWith_getLocalState_tr me stH) fun st hst =>
        Preserves.bind (Preserves.receiveSignalMsg msgH) fun msg =>
        Preserves.bind_with (preservesWith_getEntry_trEv evH) fun ⟨ev⟩ he => ?_
      cases ev with
      | SkippedKeyStored s pk n seed rIdx src =>
        have hseed := he s pk n seed rIdx src rfl; dsimp only
        refine Preserves.bind (Preserves.guardP _) fun _ => Preserves.bind (Preserves.guardTrace _) fun _ => ?_
        rcases Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', _⟩ <;> dsimp only
        · exact Preserves.failure
        · exact Preserves.bind (hSend _) fun _ => Preserves.bind (Preserves.receiveMessage _) fun _ =>
            Preserves.bind (Preserves.verifyMacAndDecrypt _ _ _ _) fun _ =>
            Preserves.bind (preservesOpt_logTR_inert none _) fun _ =>
            Preserves.bind (preservesOpt_logTR_inert none _) fun _ =>
            resolve_logMessageKeyAndStore none me _ .receiver _ _ _ _ _ _ hseed
              ⟨hst.rkValid, hst.cksValid, hst.recvValid, hst.dhsZero, hst.rkStep, hst.cksStep⟩
              (fun _ h => nomatch h)
      | _ => exact Preserves.failure)
    (fun me stH k => by
      unfold DY.Libsignal.TripleRatchet.exposeKey
      refine Preserves.bind_with (preservesWith_getLocalState_tr me stH) fun st hst => ?_
      cases k <;> dsimp only
      · exact Preserves.bind (Preserves.logEvent fun _ h => h.append_tr_nonHonestDH
          (h.2.append_trEv (hrk := fun _ _ _ he => by injection he with _ hrk _; exact hrk ▸ hst.rkStep)))
          fun _ => hSend _
      · exact Preserves.bind (Preserves.logEvent fun _ h => h.append_tr_nonHonestDH
          (h.2.append_trEv (hdhs := fun _ _ _ he => by cases he; exact hst.dhsZero))) fun _ => hSend _
      · exact Preserves.bind (Preserves.logEvent fun _ h => h.append_tr_nonHonestDH
          (h.2.append_trEv (hcks := fun _ _ _ _ he => by injection he with _ hck _ _; exact hck ▸ hst.cksStep)))
          fun _ => hSend _
      · rcases findRecvChain st.recv _ with _ | _ <;> dsimp only
        · exact Preserves.failure
        · exact Preserves.bind (preservesOpt_logTR_inert none _) fun _ => hSend _)
    hReach

theorem honestDH_event_imp_stored {tr : ExecTrace} (hReach : tr.Reachable reachability)
    {s : SessionInfo} {d : Bytes} {r : Nat} (h : tr.EventLogged (TREvent.HonestDH s d r)) :
    ∃ me st j, StateStoredAt me st j tr ∧ st.dhs = d :=
  ((compInv_reachable hReach).1 s d r h).elim (fun h => nomatch h) id

theorem not_dhs_excuses_msgKey {tr : ExecTrace} {Knows : Bytes → Prop}
    (hReach : tr.Reachable reachability) {mk : Bytes}
    (hmk : (mkTestTracePredicates tr Knows).MessageKey mk) {d : Bytes}
    (hd : (∃ s' i', tr.EventLogged (TREvent.ExposedDHs s' d i')) ∨
      (mkTestTracePredicates tr Knows).HonestDH d) :
    mk ≠ d ∧ ¬ DerivesMsgKey d mk ∧ ∀ ck, ¬ (DerivesChain d ck ∧ DerivesMsgKey ck mk) := by
  have hShape := (compInv_reachable hReach).2
  rcases hmk with ⟨pq, s, dir, n, i, p, hev⟩
  have hd0 : saltDepth d = 0 := by
    rcases hd with ⟨s', i', he⟩ | ⟨s', i', hh⟩ | ⟨me, st, j, hst, rfl⟩
    · exact hShape.exposedDHsZero s' d i' he
    · exact hShape.honestDHZero s' d i' hh
    · exact (hShape.storedOK me st j hst).dhsZero
  exact not_excused_of_validSeed_of_saltDepth_zero (hShape.msgKeySeedValid s dir mk pq n i p hev) hd0

/-- No reachable trace logs `ExposedCKs s keys.ck n r` for any completed handshake's `keys`. -/
theorem exposedCKs_handshakeCk_dead_shared : ∀ tr : ExecTrace, tr.Reachable reachability →
    ¬ ∃ s j keys n r, tr.EventLogged (ComposedEvent.HandshakeSession s j) ∧
      HandshakeKeysAt tr j keys ∧ tr.EventLogged (TREvent.ExposedCKs s keys.ck n r) := by
  intro tr hR ⟨s, j, keys, n, r, _, hK, hE⟩
  have hShape := (compInv_reachable hR).2
  obtain ⟨ikm, rfl⟩ := hShape.handshakeKdf j keys hK
  rcases hShape.exposedCKs s (pqxdhKdf ikm).ck n r hE with ⟨r₀, p₀, s₀, hcc⟩ | ⟨ck₀, hck⟩
  · exact pqxdhKdf_ck_ne_createChain_snd ikm r₀ p₀ s₀ hcc
  · exact pqxdhKdf_ck_ne_kdfCk_fst ikm ck₀ hck

/-- No reachable trace logs `ExposedRK s keys.rk r` for any completed handshake's `keys`. -/
theorem exposedRK_handshakeRk_dead_shared : ∀ tr : ExecTrace, tr.Reachable reachability →
    ¬ ∃ s j keys r, tr.EventLogged (ComposedEvent.HandshakeSession s j) ∧
      HandshakeKeysAt tr j keys ∧ tr.EventLogged (TREvent.ExposedRK s keys.rk r) := by
  intro tr hR ⟨s, j, keys, r, _, hK, hE⟩
  have hShape := (compInv_reachable hR).2
  obtain ⟨ikm, rfl⟩ := hShape.handshakeKdf j keys hK
  obtain ⟨r₀, p₀, s₀, hrk⟩ := hShape.exposedRK s (pqxdhKdf ikm).rk r hE
  exact pqxdhKdf_rk_ne_createChain_fst ikm r₀ p₀ s₀ hrk

end

end Symbolic.Proofs.Tests.Shared.ExplanationTightness.CompromisedTraces
