/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSim
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState

/-!
# Per-Step Forward Simulation for the 9 Reachable Composed-Model Transitions

Proves lockstep forward simulation (`PreCond`, `LocalOk`, `ok`, `next`, `TraceRel`) across all 9
reachable steps (`network`, `aliceStart`, `bobStart`, `messageEncrypt`, `messageDecrypt`,
`messageDecryptSkipped`, `exposeKey`, `exposeSpqr`, `exposeSkipped`) and rules out
`messageEncryptAbort` (`messageEncryptAbort_ok_false`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSimRuns

open scoped DY.Libsignal.Composed
open DY (ExecTrace ExecTraceTypes Participant ReachabilityConfig Trace Traceful)
open DY.Libsignal.PQXDH
  (AliceHandshakeOut BobHandshakeOut BobKeyHandles BundleHandles HandshakeKeys KeyKind PQXDHEvent
   PQXDHState PreKeyMsgHandles aliceAgreement aliceHandshake bobAgreement bobHandshake encodeEC
   encodeKEM getKey lookupIdentity pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.TripleRatchet
  (DRState KeyComponent KeyDir MessageKeys PendingDecrypt RecvChain SessionInfo TREvent TRSignalMsg
   TRState chainKeyAt computeMac consumeMessageKey createChain decryptInMemory dhRatchetStep
   ensureReceiverChain exposeKey exposeSkipped exposeSpqr findRecvChain initAliceState initBobState
   isCurrentSnapshot isSkippedChainCurrent kdfCk logMessageKeyAndStore logSkippedKeys messageDecrypt
   messageDecryptSkipped messageEncrypt messageEncryptAbort messageVersion parseTrSignalMsg
   pushRecvChain receiveSignalMsg receiverKeyUsedB recvHalfStep setRecvChain skippedKeyUsedB
   skippedSeeds trHonestWireMsg trMsgKeys verifyMacAndDecrypt)
open DY.Libsignal.Composed (ComposedEvent aliceStart bobStart)
open DY.Libsignal.Composed.Refinement
  (Step encryptAbortAfterSpqrIdx encryptOwnSpqrKeyIdx lastSent randTerm stepIn)
open Symbolic.Swarm.CREF.TR (EvE NetE RndE)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge (baseLen)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TraceRunKit
  (CEvE TREvE TRStE append_length randTerm_ne_of_ts_ne run_bind_eq run_bind_pair run_bind_some
   run_genRand_eq run_getEntry_trEv_some run_getKey_of run_getKey_some run_getLocalState_of
   run_getLocalState_some run_guardTrace_of run_guardTrace_some run_guard_of run_guard_pure_of
   run_guard_some run_le run_logEvent_eq run_lookupIdentity_of run_lookupIdentity_some run_pure_eq
   run_receiveMessage_of run_receiveMessage_some run_receiveSignalMsg_of run_receiveSignalMsg_some
   run_sendMessage_eq run_storeLocalState_eq run_traceLength_eq stepIn_next_eq stepIn_ok_eq
   stepIn_ok_exists stepIn_ok_of_some stepIn_preCond_eq stepIn_preCond_of)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (concat_inj termDepth termDepth_concat termDepth_dhPk termDepth_rand)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs
  (ProjCfg SafeTerm isFillKemPk isFillKemRej isFillSign projTerm projTerm_concat projTerm_dhPk
   projTerm_kemEncap projTerm_kemPk projTerm_kemRej projTerm_kemSS projTerm_sign projTerm_sym
   projTerm_vk safeTerm_concat safeTerm_dhPk safeTerm_kemEncap safeTerm_kemPk safeTerm_kemSS
   safeTerm_sym safeTerm_trWire)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProj
  (FillAllowed fillAllowed_concat fillAllowed_dhPk fillAllowed_kemEncap fillAllowed_kemPk
   fillAllowed_kemSS fillAllowed_rand fillAllowed_sym fillAllowed_trWire projTerm_literalToBytes
   projTerm_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjAlg
  (EncapKnown NoIkBInUnwrap encapKnown_concat encapKnown_dhPk encapKnown_kemEncap encapKnown_kemPk
   encapKnown_kemSS encapKnown_sym encapKnown_trWire fillAllowed_litByte fillAllowed_mono
   kdfExtract_length noIkB_concat noIkB_dhPk noIkB_kemEncap noIkB_kemPk noIkB_kemSS noIkB_sym
   noIkB_trWire ProjKnowsInv projDRState projHandshakeKeys projRecvChain projSessionInfo
   projTRSignalMsg projTRState projTerm_agree projTerm_computeMac projTerm_consumeMessageKey
   projTerm_createChain projTerm_findRecvChain projTerm_initAliceState projTerm_initBobState
   projTerm_isCanonicalKey projTerm_kdfCk projTerm_kemDecap_bob projTerm_kemPk_eq_bob_iff
   projTerm_normalizeX25519Key projTerm_pqxdhIkm projTerm_pqxdhKdf projTerm_pushRecvChain
   projTerm_recvHalfStep projTerm_setRecvChain projTerm_spqrRecv projTerm_spqrSend
   projTerm_symDec_some projTerm_trHonestWireMsg projTerm_trMsgKeys projTerm_x25519LowOrder
   safeTerm_litByte safeTerm_verify_bob_eq_true)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSim
  (ComposedEventSafe PQXDHEventSafe RecvChainSafe TREventSafe TRStateSafe TermSafe
   TraceDepthLe TraceRel baseTotal maxDepthTRState parseTrSignalMsg_subterms
   parseTrSignalMsg_termDepth_lt projComposedEvent projKeyComponent projPQXDHEvent projStep
   projTREvent projTerm_parseTrSignalMsg_of_trunc8_kdf safeTerm_ne_baseA safeTerm_randTerm_5
   step_network_next step_network_ok step_network_preCond termSafe_agree termSafe_bobKemSS
   termSafe_computeMac termSafe_concat termSafe_consumeMessageKey termSafe_createChain
   termSafe_dhPk termSafe_kdfCk termSafe_literalToBytes termSafe_mono termSafe_normalizeX25519Key
   termSafe_of_projKnowsInv termSafe_parseTrSignalMsg termSafe_pqxdhIkm termSafe_pqxdhKdf
   termSafe_randTerm_0 termSafe_randTerm_10 termSafe_randTerm_22 termSafe_randTerm_ge
   termSafe_spqrInit termSafe_spqrRecv termSafe_spqrSend termSafe_symDec termSafe_trMsgKeys
   trStateSafe_mono trState_field_depths traceDepthLe_of_le traceRel_append_cEv
   traceRel_append_net traceRel_append_pqEv traceRel_append_rnd traceRel_append_trEv
   traceRel_append_trSt traceRel_attackerKnows_fwd traceRel_getMessageSentAt_inv
   traceRel_isCurrentSnapshot traceRel_isSkippedChainCurrent traceRel_opkUsedB
   traceRel_receiverKeyUsedB traceRel_skippedKeyUsedB)

/-! ## 1. `TraceRel`-Lifted Helpers and Step-Unrolling Macros -/

private theorem baseA_ge22 (cfg : ProjCfg) : 22 ≤ cfg.baseA := by
  unfold ProjCfg.baseA; cases cfg.w.withOpk <;> decide

private theorem baseLen_gt19 (cfg : ProjCfg) : 19 < baseLen cfg.w.withOpk := by
  unfold baseLen; cases cfg.w.withOpk <;> decide

private theorem run_getEntry_trEv_of {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) {i : Nat} {ev : TREvent}
    (hev : trN.getEventAt TREvent i = some ev) :
    ((DY.getEntry i : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr0).1 =
      some ⟨projTREvent cfg ev⟩ ∧
    ((DY.getEntry i : Traceful (DY.ProtocolEvent.ExecEntryT TREvent)).run tr0).2.val = tr0 := by
  have h := hr.trEv_eq i; rw [hev, Option.map_some, DY.Trace.getEventAt_eq_1] at h
  cases h0 : (tr0.at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
  | none => rw [h0] at h; cases h
  | some e0 =>
    rw [h0, Option.some.injEq] at h; cases e0; dsimp only at h; subst h
    simp [DY.getEntry_eq_1, DY.Traceful.run_mk, h0]

private theorem traceRel_getLocalState_tr {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) {me : Participant} {i : Nat} {st : TRState}
    (h : trN.getLocalStateAt TRState i = some ⟨me, st⟩) :
    tr0.getLocalStateAt TRState i = some ⟨me, projTRState cfg st⟩ := by
  rw [hr.trSt_eq i, h]; rfl

private theorem termSafe_of_msg {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) {i : Nat} {m : DY.Bytes} (h : trN.getMessageSentAt i = some m) :
    TermSafe cfg trN tr0 m :=
  termSafe_of_projKnowsInv cfg (traceRel_getMessageSentAt_inv hr h)

private theorem run_genRand_rel {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) (sz : Nat) :
    ((DY.Random.genRand sz).run tr0).1 = some (randTerm trN.length sz) ∧
    ((DY.Random.genRand sz).run tr0).2.val = tr0.append (RndE sz) := by
  simpa only [hr.len_eq] using run_genRand_eq sz tr0

private theorem net_append_depth {M : Nat} {tr₁ tr₂ : ExecTrace} {m : DY.Bytes}
    (hle : tr₁.append (NetE m) ≤ tr₂) (hd : TraceDepthLe M tr₂) : termDepth m ≤ M :=
  (traceDepthLe_of_le hle hd).1 tr₁.length m (by
    rw [DY.Trace.getMessageSentAt_eq_1,
      Symbolic.Swarm.COMPOSED.CompPresPQXDH.at?_append_eq tr₁ (NetE m)])

local macro "trace_le_append" : tactic =>
  `(tactic| repeat' (first
    | exact DY.Trace.le_refl _
    | exact DY.Trace.append_le _ _
    | apply DY.Trace.le_trans _ _ _ _ (DY.Trace.append_le _ _)
    | assumption))

local macro "ts_mono" cfg:ident h:term:max : term =>
  `(termSafe_mono $cfg (by trace_le_append) (by trace_le_append) $h)

local macro "unroll_step" h:ident r:ident h1:ident h2:ident htr:ident lem:ident hx:ident : tactic =>
  `(tactic| (
    obtain ⟨$r, $h1, $h2, $htr⟩ := run_bind_some $h
    obtain ⟨$hx, ht_⟩ := $lem $h1
    rw [ht_] at $h2:ident $htr:ident))

local macro "unroll_unit" h:ident h1:ident h2:ident htr:ident lem:ident hx:ident : tactic =>
  `(tactic| (
    obtain ⟨_, $h1, $h2, $htr⟩ := run_bind_some $h
    obtain ⟨$hx, ht_⟩ := $lem $h1
    rw [ht_] at $h2:ident $htr:ident))

local macro "unroll_rand" h:ident r:ident h2:ident htr:ident sz:term:max tr:term:max : tactic =>
  `(tactic| (
    obtain ⟨$r, h1_, $h2, $htr⟩ := run_bind_some $h
    have ⟨hv_, ht_⟩ := run_genRand_eq $sz $tr
    rw [hv_] at h1_; injection h1_ with heq_; subst heq_
    rw [ht_] at $h2:ident $htr:ident))

private theorem projTerm_id_dhPk (cfg : ProjCfg) {t : DY.Bytes}
    (hne : t ≠ randTerm cfg.baseA 32) :
    projTerm cfg (DY.DiffieHellman.dhPk t) = DY.DiffieHellman.dhPk (projTerm cfg t) := by
  rw [projTerm_dhPk]; simp [hne]

private theorem projTerm_dhPk_rand (cfg : ProjCfg) {ts n : Nat} (hne : ts ≠ cfg.baseA) :
    projTerm cfg (DY.DiffieHellman.dhPk (randTerm ts n)) =
      DY.DiffieHellman.dhPk (randTerm ts n) := by
  rw [projTerm_dhPk]; simp [randTerm_ne_of_ts_ne hne, projTerm_randTerm]

private theorem termSafe_bobPqPk (cfg : ProjCfg) (trN tr0 : ExecTrace) :
    TermSafe cfg trN tr0 (DY.PQKem.kemPk (randTerm 16 64)) :=
  ⟨(safeTerm_kemPk cfg _).mpr (Or.inl rfl), (noIkB_kemPk _).mpr trivial,
   (fillAllowed_kemPk cfg _ _).mpr
     ⟨fun hf => absurd hf (fun hm => hm.1 rfl), (fillAllowed_rand cfg _ ⟨16, 64⟩).mpr trivial⟩,
   (encapKnown_kemPk cfg tr0 _).mpr trivial⟩

private theorem termSafe_bobIk (cfg : ProjCfg) (trN tr0 : ExecTrace) :
    TermSafe cfg trN tr0 (DY.DiffieHellman.dhPk (randTerm 5 32)) :=
  termSafe_dhPk cfg (safeTerm_randTerm_5 cfg) ((fillAllowed_rand cfg _ ⟨5, 32⟩).mpr trivial)

private theorem projTerm_bob_sig (cfg : ProjCfg) {ts : Nat} {msg : DY.Bytes}
    (h1 : ts ≠ cfg.baseA + 1) (h2 : ts ≠ cfg.baseA + 7) (h3 : ts ≠ 27)
    (h4 : ¬ isFillSign cfg (randTerm ts 64)) (hmsg : projTerm cfg msg = msg) :
    projTerm cfg (DY.Signature.sign (randTerm 5 32) (randTerm ts 64) msg) =
      DY.Signature.sign (randTerm 5 32) (randTerm ts 64) msg := by
  classical
  let x : DY.Signature.Sign.SubF DY.Bytes := ⟨randTerm 5 32, randTerm ts 64, msg⟩
  change projTerm cfg x.pack = _; rw [projTerm_sign]
  have hx1 : x.pack ≠ cfg.extraSigSpkA := fun hm =>
    randTerm_ne_of_ts_ne h1 (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp hm))
  have hx2 : x.pack ≠ cfg.extraSigPqA := fun hm =>
    randTerm_ne_of_ts_ne h2 (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp hm))
  have hx3 : ¬ (cfg.w.withOpk = true ∧ x.pack = ProjCfg.extraSigOtB) := fun ⟨_, hm⟩ =>
    randTerm_ne_of_ts_ne h3 (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp hm))
  simp only [hx1, hx2, hx3, h4, ↓reduceIte, x, projTerm_randTerm, hmsg]

private theorem sim_trEv_send_pair {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) (ev : TREvent) (val : DY.Bytes)
    (hevs : TREventSafe cfg trN tr0 ev) (hvs : TermSafe cfg trN tr0 val) :
    ((do DY.ProtocolEvent.logEvent ev; DY.Network.sendMessage val).run trN).2.val =
      (trN.append (TREvE ev)).append (NetE val) ∧
    ((do DY.ProtocolEvent.logEvent (projTREvent cfg ev)
         DY.Network.sendMessage (projTerm cfg val)).run tr0).1 =
      some (tr0.append (TREvE (projTREvent cfg ev))).length ∧
    ((do DY.ProtocolEvent.logEvent (projTREvent cfg ev)
         DY.Network.sendMessage (projTerm cfg val)).run tr0).2.val =
      (tr0.append (TREvE (projTREvent cfg ev))).append (NetE (projTerm cfg val)) ∧
    (TraceDepthLe cfg.M ((trN.append (TREvE ev)).append (NetE val)) →
      TraceRel cfg ((trN.append (TREvE ev)).append (NetE val))
        ((tr0.append (TREvE (projTREvent cfg ev))).append (NetE (projTerm cfg val)))) := by
  have hN := run_bind_pair (f := fun _ => DY.Network.sendMessage val)
    (run_logEvent_eq ev trN) (run_sendMessage_eq val (trN.append (TREvE ev)))
  have h0 := run_bind_pair (f := fun _ => DY.Network.sendMessage (projTerm cfg val))
    (run_logEvent_eq (projTREvent cfg ev) tr0)
    (run_sendMessage_eq (projTerm cfg val) (tr0.append (TREvE (projTREvent cfg ev))))
  exact ⟨hN.2, h0.1, h0.2, fun hd2 =>
    traceRel_append_net (traceRel_append_trEv hr hevs)
      (termSafe_mono cfg (DY.Trace.append_le _ _) (DY.Trace.append_le _ _) hvs)
      (net_append_depth (DY.Trace.le_refl _) hd2)⟩

/-! ## 2. Shared `decryptInMemory` / `PendingDecrypt` Simulation -/

private noncomputable def projPendingDecrypt (cfg : ProjCfg) (p : PendingDecrypt) :
    PendingDecrypt :=
  { st := projTRState cfg p.st, msg := projTRSignalMsg cfg p.msg
    c := projRecvChain cfg p.c, c' := projRecvChain cfg p.c', ratcheted := p.ratcheted
    spqr' := projTerm cfg p.spqr', pqSalt := projTerm cfg p.pqSalt
    seed := projTerm cfg p.seed, plaintext := projTerm cfg p.plaintext }

private structure PendingDecryptSafe (cfg : ProjCfg) (trN tr0 : ExecTrace)
    (p : PendingDecrypt) : Prop where
  hst : TRStateSafe cfg trN tr0 p.st
  hwire : TermSafe cfg trN tr0 p.msg.wire
  hmac : TermSafe cfg trN tr0 p.msg.mac
  hrk : TermSafe cfg trN tr0 p.msg.ratchetKey
  hct : TermSafe cfg trN tr0 p.msg.ciphertext
  hpq : TermSafe cfg trN tr0 p.msg.pqRatchet
  hc : RecvChainSafe cfg trN tr0 p.c
  hc' : RecvChainSafe cfg trN tr0 p.c'
  hspqr' : TermSafe cfg trN tr0 p.spqr'
  hpqSalt : TermSafe cfg trN tr0 p.pqSalt
  hseed : TermSafe cfg trN tr0 p.seed
  hpt : TermSafe cfg trN tr0 p.plaintext
  hrecv_dep : ∀ c ∈ p.st.recv, termDepth c.ratchetKey ≤ cfg.M
  hc'_dep : termDepth p.c'.ratchetKey ≤ cfg.M

private theorem pendingDecryptSafe_mono (cfg : ProjCfg) {trN trN' tr0 tr0' : ExecTrace}
    (hN : trN ≤ trN') (h0 : tr0 ≤ tr0') {p : PendingDecrypt}
    (hp : PendingDecryptSafe cfg trN tr0 p) : PendingDecryptSafe cfg trN' tr0' p where
  hst := trStateSafe_mono cfg hN h0 hp.hst
  hwire := termSafe_mono cfg hN h0 hp.hwire
  hmac := termSafe_mono cfg hN h0 hp.hmac
  hrk := termSafe_mono cfg hN h0 hp.hrk
  hct := termSafe_mono cfg hN h0 hp.hct
  hpq := termSafe_mono cfg hN h0 hp.hpq
  hc := ⟨termSafe_mono cfg hN h0 hp.hc.1, termSafe_mono cfg hN h0 hp.hc.2⟩
  hc' := ⟨termSafe_mono cfg hN h0 hp.hc'.1, termSafe_mono cfg hN h0 hp.hc'.2⟩
  hspqr' := termSafe_mono cfg hN h0 hp.hspqr'
  hpqSalt := termSafe_mono cfg hN h0 hp.hpqSalt
  hseed := termSafe_mono cfg hN h0 hp.hseed
  hpt := termSafe_mono cfg hN h0 hp.hpt
  hrecv_dep := hp.hrecv_dep
  hc'_dep := hp.hc'_dep

private theorem sim_ensureReceiverChain {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0)
    {st0 : TRState} {theirPk : DY.Bytes} {res : TRState × RecvChain × Bool}
    (hst0 : TRStateSafe cfg trN tr0 st0)
    (hdrecv0 : ∀ c ∈ st0.recv, termDepth c.ratchetKey ≤ cfg.M)
    (hpk : TermSafe cfg trN tr0 theirPk) (hdpk : termDepth theirPk ≤ cfg.M)
    (hrun : ((ensureReceiverChain st0 theirPk).run trN).1 = some res) :
    ((ensureReceiverChain (projTRState cfg st0) (projTerm cfg theirPk)).run tr0).1 =
      some (projTRState cfg res.1, projRecvChain cfg res.2.1, res.2.2) ∧
    TraceRel cfg ((ensureReceiverChain st0 theirPk).run trN).2.val
      ((ensureReceiverChain (projTRState cfg st0) (projTerm cfg theirPk)).run tr0).2.val ∧
    TRStateSafe cfg ((ensureReceiverChain st0 theirPk).run trN).2.val
      ((ensureReceiverChain (projTRState cfg st0) (projTerm cfg theirPk)).run tr0).2.val res.1 ∧
    RecvChainSafe cfg ((ensureReceiverChain st0 theirPk).run trN).2.val
      ((ensureReceiverChain (projTRState cfg st0) (projTerm cfg theirPk)).run tr0).2.val res.2.1 ∧
    (∀ c ∈ res.1.recv, termDepth c.ratchetKey ≤ cfg.M) ∧
    termDepth res.2.1.ratchetKey ≤ cfg.M := by
  have hfind := projTerm_findRecvChain cfg hM (recv := st0.recv) (theirPk := theirPk)
    (fun c hc => ⟨(hst0.2.2.2.2.2.2.2 c hc).1.1, hdrecv0 c hc⟩) ⟨hpk.1, hdpk⟩
  unfold ensureReceiverChain at hrun ⊢
  rw [show (projTRState cfg st0).recv = st0.recv.map (projRecvChain cfg) from rfl, ← hfind]
  cases hf : findRecvChain st0.recv theirPk with
  | some c =>
    rw [hf] at hrun; simp only [Option.map_some, DY.Traceful.run_pure, Option.some.injEq] at hrun ⊢
    subst hrun; have hc_mem := List.mem_of_find?_eq_some hf
    exact ⟨rfl, hr, hst0, hst0.2.2.2.2.2.2.2 c hc_mem, hdrecv0, hdrecv0 c hc_mem⟩
  | none =>
    rw [hf] at hrun; simp only [Option.map_none]
    obtain ⟨⟨st', c⟩, hdh1, hdh2, hdh_tr⟩ := run_bind_some hrun
    simp only [DY.Traceful.run_pure, Option.some.injEq] at hdh2 hdh_tr; subst hdh2
    unfold dhRatchetStep at hdh1 hdh_tr
    have hrh := projTerm_recvHalfStep cfg (st := st0.toDRState) (theirPk := theirPk)
      (safeTerm_ne_baseA cfg hst0.2.2.2.1.1)
    cases hrhs : recvHalfStep st0.toDRState theirPk with
    | none => rw [hrhs, DY.Traceful.run_failure] at hdh1; cases hdh1
    | some rc =>
      rcases rc with ⟨rk1, c0⟩; rw [hrhs] at hdh1 hdh_tr; dsimp only at hdh1 hdh_tr
      unroll_rand hdh1 dhs hrnd2 hrnd_tr 32 trN
      simp only [DY.Traceful.run_pure, Option.some.injEq] at hrnd2 hrnd_tr
      injection hrnd2 with hst_eq hc_eq; subst hst_eq hc_eq
      have htrN_val : ((do let (st', c) ← dhRatchetStep st0 theirPk; pure (st', c, true)).run trN).2.val =
          trN.append (RndE 32) := by
        unfold dhRatchetStep; rw [hrhs]; dsimp only; rw [hdh_tr, hrnd_tr]
      have hrh0 : recvHalfStep (projTRState cfg st0).toDRState (projTerm cfg theirPk) =
          some (projTerm cfg rk1, projRecvChain cfg c0) := by
        change recvHalfStep (projDRState cfg st0.toDRState) (projTerm cfg theirPk) = _
        rw [← hrh, hrhs]; rfl
      have hdhs_safe : TermSafe cfg (trN.append (RndE 32)) (tr0.append (RndE 32))
          (randTerm trN.length 32) := termSafe_randTerm_ge cfg _ _ hr.base_le
      have hcc := projTerm_createChain cfg (rk := rk1) (theirPk := theirPk)
        (safeTerm_ne_baseA cfg hdhs_safe.1)
      have hr0_res :
          ((do let (st', c) ← dhRatchetStep (projTRState cfg st0) (projTerm cfg theirPk)
               pure (st', c, true)).run tr0).1 =
            some (projTRState cfg { st0 with
              rk := (createChain rk1 theirPk (randTerm trN.length 32)).1,
              dhs := randTerm trN.length 32,
              cks := (createChain rk1 theirPk (randTerm trN.length 32)).2,
              ns := 0, pn := if st0.ns = 0 then 0 else st0.ns - 1, rIdx := st0.rIdx + 2,
              recv := pushRecvChain st0.recv c0 }, projRecvChain cfg c0, true) ∧
          ((do let (st', c) ← dhRatchetStep (projTRState cfg st0) (projTerm cfg theirPk)
               pure (st', c, true)).run tr0).2.val = tr0.append (RndE 32) := by
        unfold dhRatchetStep; rw [hrh0]; dsimp only
        refine run_bind_pair (run_bind_pair (run_genRand_rel hr 32) (run_pure_eq _ _)) ?_
        have hpe := run_pure_eq
          ({ projTRState cfg st0 with
              rk := (createChain (projTerm cfg rk1) (projTerm cfg theirPk) (randTerm trN.length 32)).1,
              dhs := randTerm trN.length 32,
              cks := (createChain (projTerm cfg rk1) (projTerm cfg theirPk) (randTerm trN.length 32)).2,
              ns := 0, pn := if (projTRState cfg st0).ns = 0 then 0 else (projTRState cfg st0).ns - 1,
              rIdx := (projTRState cfg st0).rIdx + 2,
              recv := pushRecvChain (projTRState cfg st0).recv (projRecvChain cfg c0) },
            projRecvChain cfg c0, true) (tr0.append (RndE 32))
        refine ⟨hpe.1.trans ?_, hpe.2⟩
        congr 1; congr 1; unfold projTRState projDRState; simp only [projTerm_randTerm] at hcc ⊢
        congr 1; congr 1
        · exact (congrArg Prod.fst hcc).symm
        · exact (congrArg Prod.snd hcc).symm
        · exact (projTerm_pushRecvChain cfg st0.recv c0).symm
      have hst0' := trStateSafe_mono cfg (DY.Trace.append_le trN (RndE 32)) (DY.Trace.append_le tr0 (RndE 32)) hst0
      have hpk' := termSafe_mono cfg (DY.Trace.append_le trN (RndE 32)) (DY.Trace.append_le tr0 (RndE 32)) hpk
      have hrk1_c0 : rk1 = (createChain st0.rk theirPk st0.dhs).1 ∧
          c0 = { ratchetKey := theirPk, chainKey := (createChain st0.rk theirPk st0.dhs).2,
                 index := 0, rIdx := st0.rIdx + 2 } := by
        unfold recvHalfStep at hrhs; split at hrhs; cases hrhs
        injection hrhs with h; exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
      have hcc1 := termSafe_createChain cfg hst0'.2.2.1 hpk' hst0'.2.2.2.1
      have hc0_safe : RecvChainSafe cfg (trN.append (RndE 32)) (tr0.append (RndE 32)) c0 :=
        hrk1_c0.2 ▸ ⟨hpk', hcc1.2⟩
      have hcc2 := termSafe_createChain cfg (hrk1_c0.1 ▸ hcc1.1) hpk' hdhs_safe
      refine ⟨hr0_res.1, by rw [htrN_val, hr0_res.2]; exact traceRel_append_rnd hr 32,
        by rw [htrN_val, hr0_res.2]
           exact ⟨hst0'.1, hst0'.2.1, hcc2.1, hdhs_safe, hcc2.2, hst0'.2.2.2.2.2.1,
             hst0'.2.2.2.2.2.2.1, fun c hc => (List.mem_append.mp (List.mem_of_mem_drop hc)).elim
               (hst0'.2.2.2.2.2.2.2 c) (fun h2 => by simp only [List.mem_singleton] at h2; subst h2; exact hc0_safe)⟩,
        by rw [htrN_val, hr0_res.2]; exact hc0_safe,
        fun c hc => (List.mem_append.mp (List.mem_of_mem_drop hc)).elim (hdrecv0 c)
          (fun h2 => by simp only [List.mem_singleton] at h2; subst h2; rw [hrk1_c0.2]; exact hdpk),
        by rw [hrk1_c0.2]; exact hdpk⟩

private theorem sim_verifyMacAndDecrypt {cfg : ProjCfg} {st : TRState} {msg : TRSignalMsg}
    {pqSalt seed pt : DY.Bytes} {trN tr0 : ExecTrace}
    (hct_safe : TermSafe cfg trN tr0 msg.ciphertext)
    (hrun : ((verifyMacAndDecrypt st msg pqSalt seed).run trN).1 = some pt) :
    ((verifyMacAndDecrypt (projTRState cfg st) (projTRSignalMsg cfg msg)
        (projTerm cfg pqSalt) (projTerm cfg seed)).run tr0).1 = some (projTerm cfg pt) ∧
    ((verifyMacAndDecrypt st msg pqSalt seed).run trN).2.val = trN ∧
    ((verifyMacAndDecrypt (projTRState cfg st) (projTRSignalMsg cfg msg)
        (projTerm cfg pqSalt) (projTerm cfg seed)).run tr0).2.val = tr0 ∧
    TermSafe cfg trN tr0 pt ∧
    ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b) := by
  unfold verifyMacAndDecrypt at hrun ⊢
  unroll_unit hrun h1 h2 htr1 run_guard_some hmac
  have hdec : (DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv
      msg.ciphertext : Option DY.Bytes) = some pt := by
    simpa [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, DY.Traceful.run_mk] using h2
  have hmk := projTerm_trMsgKeys cfg pqSalt seed
  have hmac0 : (projTRSignalMsg cfg msg).mac =
      computeMac (trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed)).macKey
        (projTRState cfg st).peerIk (projTRState cfg st).myIk (projTRSignalMsg cfg msg).wire := by
    dsimp only [projTRSignalMsg, projTRState, projDRState]; rw [hmac, projTerm_computeMac, ← hmk]
  have hdec0 : (DY.SymEnc.symDec
      (trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed)).cipherKey
      (trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed)).iv
      (projTRSignalMsg cfg msg).ciphertext : Option DY.Bytes) = some (projTerm cfg pt) := by
    dsimp only [projTRSignalMsg]; rw [← hmk]; exact projTerm_symDec_some cfg hdec
  have hres : ((verifyMacAndDecrypt (projTRState cfg st) (projTRSignalMsg cfg msg)
        (projTerm cfg pqSalt) (projTerm cfg seed)).run tr0).1 = some (projTerm cfg pt) ∧
      ((verifyMacAndDecrypt (projTRState cfg st) (projTRSignalMsg cfg msg)
        (projTerm cfg pqSalt) (projTerm cfg seed)).run tr0).2.val = tr0 := by
    unfold verifyMacAndDecrypt
    exact run_bind_pair (run_guard_of hmac0 tr0)
      (by simp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, DY.Traceful.run_mk, hdec0])
  exact ⟨hres.1, by
      rw [htr1]
      simp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, DY.Traceful.run_mk],
    hres.2, termSafe_symDec cfg hct_safe hdec, ⟨_, _, hmac⟩⟩

private theorem sim_decryptInMemory {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0)
    {st0 : TRState} {msg : TRSignalMsg} {pqIdx : Nat} {spqrMsgIdx : UInt32} {p : PendingDecrypt}
    (hst0 : TRStateSafe cfg trN tr0 st0)
    (hdrecv0 : ∀ c ∈ st0.recv, termDepth c.ratchetKey ≤ cfg.M)
    (hmsg_safe : TermSafe cfg trN tr0 msg.wire ∧ TermSafe cfg trN tr0 msg.mac ∧
      TermSafe cfg trN tr0 msg.ratchetKey ∧ TermSafe cfg trN tr0 msg.ciphertext ∧
      TermSafe cfg trN tr0 msg.pqRatchet)
    (hdpk : termDepth msg.ratchetKey ≤ cfg.M)
    (hrun : ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run trN).1 = some p)
    (hd_after : TraceDepthLe cfg.M ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run trN).2.val) :
    ((decryptInMemory (projTRState cfg st0) (projTRSignalMsg cfg msg) pqIdx spqrMsgIdx).run tr0).1 =
      some (projPendingDecrypt cfg p) ∧
    TraceRel cfg ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run trN).2.val
      ((decryptInMemory (projTRState cfg st0) (projTRSignalMsg cfg msg) pqIdx spqrMsgIdx).run tr0).2.val ∧
    PendingDecryptSafe cfg ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run trN).2.val
      ((decryptInMemory (projTRState cfg st0) (projTRSignalMsg cfg msg) pqIdx spqrMsgIdx).run tr0).2.val p ∧
    ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b) := by
  unfold decryptInMemory at hrun hd_after ⊢
  obtain ⟨⟨st, c, ratcheted⟩, h1, h2, htr1⟩ := run_bind_some hrun
  have ⟨h1_0, hr1, hst1, hc1, hdrecv1, hdc1⟩ :=
    sim_ensureReceiverChain hM hr hst0 hdrecv0 hmsg_safe.2.2.1 hdpk h1
  set trN1 := ((ensureReceiverChain st0 msg.ratchetKey).run trN).2.val
  set tr01 := ((ensureReceiverChain (projTRState cfg st0) (projTerm cfg msg.ratchetKey)).run tr0).2.val
  have hleN01 : trN ≤ trN1 := run_le _ trN; have hle001 : tr0 ≤ tr01 := run_le _ tr0
  dsimp only at h2 htr1
  cases hcmk : consumeMessageKey c msg.counter with
  | none => rw [hcmk, DY.Traceful.run_failure] at h2; cases h2
  | some sc =>
    rcases sc with ⟨seed, c'⟩; rw [hcmk] at h2 htr1; dsimp only at h2 htr1
    cases hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with
    | none => rw [hspqr, DY.Traceful.run_failure] at h2; cases h2
    | some sk =>
      rcases sk with ⟨spqr', key⟩; rw [hspqr] at h2 htr1; dsimp only at h2 htr1
      obtain ⟨_, h3, h4, htr2⟩ := run_bind_some h2
      rw [(run_sendMessage_eq key trN1).2] at h4 htr2
      unroll_step h4 pqSalt h5 h6 htr3 run_receiveMessage_some hpq
      obtain ⟨pt, h7, h8, htr4⟩ := run_bind_some h6
      simp only [DY.Traceful.run_pure, Option.some.injEq] at h8 htr4; subst h8
      have htrN_final : ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run trN).2.val = trN1.append (NetE key) := by
        unfold decryptInMemory; rw [htr1, htr2, htr3, htr4]
        exact (sim_verifyMacAndDecrypt (tr0 := tr01)
          (termSafe_mono cfg (DY.Trace.le_trans _ _ _ hleN01 (DY.Trace.append_le _ _)) hle001 hmsg_safe.2.2.2.1) h7).2.1
      have htrN_unf := htrN_final; unfold decryptInMemory at htrN_unf
      have hspqr_safe := termSafe_spqrRecv cfg hst1.2.2.2.2.2.2.1 (termSafe_mono cfg hleN01 hle001 hmsg_safe.2.2.2.2) hspqr
      have hr2 := traceRel_append_net hr1 hspqr_safe.2 (net_append_depth (DY.Trace.le_refl _) (by rwa [htrN_unf] at hd_after))
      set trN2 := trN1.append (NetE key); set tr02 := tr01.append (NetE (projTerm cfg key))
      have hleN12 : trN1 ≤ trN2 := DY.Trace.append_le trN1 _; have hle012 : tr01 ≤ tr02 := DY.Trace.append_le tr01 _
      have hleN02 := DY.Trace.le_trans _ _ _ hleN01 hleN12; have hle002 := DY.Trace.le_trans _ _ _ hle001 hle012
      have hpq_safe := termSafe_of_msg hr2 hpq
      have hmsg2_ct := termSafe_mono cfg hleN02 hle002 hmsg_safe.2.2.2.1
      have ⟨hv1, _, hv20, hpt_safe, hmac_trunc⟩ := sim_verifyMacAndDecrypt (tr0 := tr02) hmsg2_ct h7
      have h0_full :
          ((decryptInMemory (projTRState cfg st0) (projTRSignalMsg cfg msg) pqIdx spqrMsgIdx).run tr0).1 =
            some (projPendingDecrypt cfg { st, msg, c, c', ratcheted, spqr', pqSalt, seed, plaintext := pt }) ∧
          ((decryptInMemory (projTRState cfg st0) (projTRSignalMsg cfg msg) pqIdx spqrMsgIdx).run tr0).2.val = tr02 := by
        unfold decryptInMemory; refine run_bind_pair ⟨h1_0, rfl⟩ ?_
        have hcmk0 : consumeMessageKey (projRecvChain cfg c) msg.counter = some (projTerm cfg seed, projRecvChain cfg c') := by
          rw [← projTerm_consumeMessageKey, hcmk]; rfl
        have hspqr0 : DY.Spqr.spqrRecv (projTRState cfg st).spqr (projTRSignalMsg cfg msg).pqRatchet spqrMsgIdx =
            some (projTerm cfg spqr', projTerm cfg key) := by
          dsimp only [projTRState, projTRSignalMsg]; rw [← projTerm_spqrRecv, hspqr]; rfl
        dsimp only [projTRSignalMsg] at hcmk0 hspqr0 ⊢; rw [hcmk0]; dsimp only; rw [hspqr0]; dsimp only
        exact run_bind_pair (run_sendMessage_eq (projTerm cfg key) tr01) <|
          run_bind_pair (run_receiveMessage_of (hr2.net_proj pqIdx pqSalt hpq)) <|
          run_bind_pair ⟨hv1, hv20⟩ (run_pure_eq _ tr02)
      have hsc := termSafe_consumeMessageKey cfg
        ⟨termSafe_mono cfg hleN12 hle012 hc1.1, termSafe_mono cfg hleN12 hle012 hc1.2⟩ hcmk
      unfold decryptInMemory at h0_full
      refine ⟨h0_full.1, by rw [htrN_unf, h0_full.2]; exact hr2, ?_, hmac_trunc⟩
      rw [htrN_unf, h0_full.2]
      exact ⟨trStateSafe_mono cfg hleN12 hle012 hst1,
        termSafe_mono cfg hleN02 hle002 hmsg_safe.1, termSafe_mono cfg hleN02 hle002 hmsg_safe.2.1,
        termSafe_mono cfg hleN02 hle002 hmsg_safe.2.2.1, hmsg2_ct,
        termSafe_mono cfg hleN02 hle002 hmsg_safe.2.2.2.2,
        ⟨termSafe_mono cfg hleN12 hle012 hc1.1, termSafe_mono cfg hleN12 hle012 hc1.2⟩,
        ⟨hsc.2.1, hsc.2.2.1⟩, termSafe_mono cfg hleN12 hle012 hspqr_safe.1,
        hpq_safe, hsc.1, hpt_safe, hdrecv1, by rw [hsc.2.2.2]; exact hdc1⟩

private theorem sim_pendingLogRatchet {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hr : TraceRel cfg trN tr0) (me : Participant) {p : PendingDecrypt}
    (hp : PendingDecryptSafe cfg trN tr0 p) :
    ((p.logRatchet me).run trN).1 = some () ∧
    (((projPendingDecrypt cfg p).logRatchet me).run tr0).1 = some () ∧
    TraceRel cfg ((p.logRatchet me).run trN).2.val
      (((projPendingDecrypt cfg p).logRatchet me).run tr0).2.val := by
  unfold PendingDecrypt.logRatchet; dsimp only [projPendingDecrypt]
  by_cases hrat : p.ratcheted = true
  · simp only [hrat, ↓reduceIte]
    let ev1 : TREvent := .DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs)
    let ev2 : TREvent := .HonestDH (p.st.sessionInfo me) p.st.dhs (p.st.rIdx - 2)
    have hdhpk := projTerm_id_dhPk cfg (safeTerm_ne_baseA cfg hp.hst.2.2.2.1.1)
    have hev1 : projTREvent cfg ev1 = .DHRatchet me (projTRState cfg p.st).peer
        (projTRSignalMsg cfg p.msg).ratchetKey (DY.DiffieHellman.dhPk (projTRState cfg p.st).dhs) := by
      simp [ev1, projTREvent, projTRState, projDRState, projTRSignalMsg, hdhpk]
    have hN := run_bind_pair (f := fun _ => DY.ProtocolEvent.logEvent ev2)
      (run_logEvent_eq ev1 trN) (run_logEvent_eq ev2 (trN.append (TREvE ev1)))
    have h0 := run_bind_pair (f := fun _ => DY.ProtocolEvent.logEvent (projTREvent cfg ev2))
      (run_logEvent_eq (projTREvent cfg ev1) tr0)
      (run_logEvent_eq (projTREvent cfg ev2) (tr0.append (TREvE (projTREvent cfg ev1))))
    have hr1 := traceRel_append_trEv hr (ev := ev1)
      ⟨hp.hrk, termSafe_dhPk cfg hp.hst.2.2.2.1.1 hp.hst.2.2.2.1.2.2.1⟩
    have hr2 := traceRel_append_trEv hr1 (ev := ev2)
      ⟨termSafe_mono cfg (DY.Trace.append_le _ _) (DY.Trace.append_le _ _) hp.hst.2.2.2.2.2.1,
       termSafe_mono cfg (DY.Trace.append_le _ _) (DY.Trace.append_le _ _) hp.hst.2.2.2.1⟩
    rw [hev1] at h0 hr2; dsimp only [ev2, projTREvent] at h0
    dsimp only [ev1, ev2, projTRState, projDRState, projSessionInfo,
      DY.Libsignal.TripleRatchet.DRState.sessionInfo] at hN h0 ⊢
    exact ⟨hN.1, h0.1, by rw [hN.2, h0.2]; exact hr2⟩
  · simp only [Bool.eq_false_iff.mpr hrat, Bool.false_eq_true, ↓reduceIte, DY.Traceful.run_pure]
    exact ⟨trivial, trivial, hr⟩

private theorem sim_logSkippedKeys {cfg : ProjCfg} (s : SessionInfo) (pk : DY.Bytes)
    (rIdx srcIdx : Nat) :
    ∀ (k : Nat) (ck : DY.Bytes) (n : UInt32) (trN tr0 : ExecTrace),
      TraceRel cfg trN tr0 →
      TermSafe cfg trN tr0 s.sid → TermSafe cfg trN tr0 pk → TermSafe cfg trN tr0 ck →
      ((logSkippedKeys s pk rIdx srcIdx ck n k).run trN).1 = some () ∧
      ((logSkippedKeys (projSessionInfo cfg s) (projTerm cfg pk) rIdx srcIdx (projTerm cfg ck) n k).run tr0).1 = some () ∧
      TraceRel cfg ((logSkippedKeys s pk rIdx srcIdx ck n k).run trN).2.val
        ((logSkippedKeys (projSessionInfo cfg s) (projTerm cfg pk) rIdx srcIdx (projTerm cfg ck) n k).run tr0).2.val
  | 0, _, _, trN, tr0, hr, _, _, _ => by
    simp only [logSkippedKeys, DY.Traceful.run_pure]; exact ⟨trivial, trivial, hr⟩
  | k + 1, ck, n, trN, tr0, hr, hs, hpk, hck => by
    simp only [logSkippedKeys]
    have hkc := termSafe_kdfCk cfg hck; have hpck := projTerm_kdfCk cfg ck
    let ev : TREvent := .SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx
    have heq : projTREvent cfg ev =
        .SkippedKeyStored (projSessionInfo cfg s) (projTerm cfg pk) n (kdfCk (projTerm cfg ck)).2 rIdx srcIdx := by
      dsimp only [ev, projTREvent]; rw [← congrArg Prod.snd hpck]
    have hr1 := traceRel_append_trEv hr (ev := ev) ⟨hs, hpk, hkc.2⟩
    have hleN := DY.Trace.append_le trN (TREvE ev); have hle0 := DY.Trace.append_le tr0 (TREvE (projTREvent cfg ev))
    have ⟨ih1, ih2, ih3⟩ := sim_logSkippedKeys s pk rIdx srcIdx k (kdfCk ck).1 (n + 1) _ _ hr1
      (termSafe_mono cfg hleN hle0 hs) (termSafe_mono cfg hleN hle0 hpk) (termSafe_mono cfg hleN hle0 hkc.1)
    have hp1 : projTerm cfg (kdfCk ck).1 = (kdfCk (projTerm cfg ck)).1 := congrArg Prod.fst hpck
    rw [hp1, heq] at ih2 ih3
    have hN := run_bind_pair (f := fun _ => logSkippedKeys s pk rIdx srcIdx (kdfCk ck).1 (n + 1) k)
      (run_logEvent_eq ev trN) ⟨ih1, rfl⟩
    have h0 := run_bind_pair (f := fun _ =>
        logSkippedKeys (projSessionInfo cfg s) (projTerm cfg pk) rIdx srcIdx (kdfCk (projTerm cfg ck)).1 (n + 1) k)
      (run_logEvent_eq (TREvent.SkippedKeyStored (projSessionInfo cfg s) (projTerm cfg pk) n
        (kdfCk (projTerm cfg ck)).2 rIdx srcIdx) tr0) ⟨ih2, rfl⟩
    exact ⟨hN.1, h0.1, by rw [hN.2, h0.2]; exact ih3⟩

private noncomputable def pendingCommitTail (me : Participant) (lineageIdx : Nat)
    (p : PendingDecrypt) : Traceful Nat := do
  logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lineageIdx p.c.chainKey
    p.c.index (p.msg.counter.toNat - p.c.index.toNat)
  DY.ProtocolEvent.logEvent
    (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
  logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx
    lineageIdx { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }

private theorem sim_pendingCommitTail {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0) (me : Participant) (lineageIdx : Nat)
    {p : PendingDecrypt} (hp : PendingDecryptSafe cfg trN tr0 p) :
    ∃ idx : Nat,
      ((pendingCommitTail me lineageIdx p).run trN).1 = some idx ∧
      ((pendingCommitTail me lineageIdx (projPendingDecrypt cfg p)).run tr0).1 = some idx ∧
      TraceRel cfg ((pendingCommitTail me lineageIdx p).run trN).2.val
        ((pendingCommitTail me lineageIdx (projPendingDecrypt cfg p)).run tr0).2.val := by
  have ⟨hsk1, hsk2, hr1⟩ := sim_logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx
    lineageIdx (p.msg.counter.toNat - p.c.index.toNat) p.c.chainKey p.c.index trN tr0 hr
    hp.hst.2.2.2.2.2.1 hp.hrk hp.hc.2
  set trN1 := ((logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lineageIdx
    p.c.chainKey p.c.index (p.msg.counter.toNat - p.c.index.toNat)).run trN).2.val
  set tr01 := ((logSkippedKeys (projSessionInfo cfg (p.st.sessionInfo me))
    (projTerm cfg p.msg.ratchetKey) p.c.rIdx lineageIdx (projTerm cfg p.c.chainKey) p.c.index
    (p.msg.counter.toNat - p.c.index.toNat)).run tr0).2.val
  have hleN01 : trN ≤ trN1 := run_le _ trN; have hle001 : tr0 ≤ tr01 := run_le _ tr0
  let evR : TREvent := .Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext
  let evMK : TREvent := .MessageKey (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lineageIdx
  set trN2 := trN1.append (TREvE evR); set tr02 := tr01.append (TREvE (projTREvent cfg evR))
  set trN3 := trN2.append (TREvE evMK); set tr03 := tr02.append (TREvE (projTREvent cfg evMK))
  have hr2 := traceRel_append_trEv hr1 (ev := evR) ⟨termSafe_mono cfg hleN01 hle001 hp.hrk, termSafe_mono cfg hleN01 hle001 hp.hpt⟩
  have hr3 := traceRel_append_trEv hr2 (ev := evMK)
    ⟨ts_mono cfg hp.hst.2.2.2.2.2.1, ts_mono cfg hp.hseed, ts_mono cfg hp.hpqSalt⟩
  let stNext : TRState := { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }
  have hstNext_proj : projTRState cfg stNext =
      { projTRState cfg p.st with
        recv := setRecvChain (projTRState cfg p.st).recv (projRecvChain cfg p.c'),
        spqr := projTerm cfg p.spqr' } := by
    unfold stNext projTRState projDRState; dsimp only; congr 1; congr 1
    exact projTerm_setRecvChain cfg hM (fun c hc => ⟨(hp.hst.2.2.2.2.2.2.2 c hc).1.1, hp.hrecv_dep c hc⟩)
      ⟨hp.hc'.1.1, hp.hc'_dep⟩
  have hstNext_safe : TRStateSafe cfg trN3 tr03 stNext := by
    have hst3 : TRStateSafe cfg trN3 tr03 p.st := trStateSafe_mono cfg (by trace_le_append) (by trace_le_append) hp.hst
    refine ⟨hst3.1, hst3.2.1, hst3.2.2.1, hst3.2.2.2.1, hst3.2.2.2.2.1, hst3.2.2.2.2.2.1,
      ts_mono cfg hp.hspqr', fun c hc => ?_⟩
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc; split
    · exact ⟨ts_mono cfg hp.hc'.1, ts_mono cfg hp.hc'.2⟩
    · exact hst3.2.2.2.2.2.2.2 c0 hc0
  have hN : ((pendingCommitTail me lineageIdx p).run trN).1 = some trN3.length ∧
      ((pendingCommitTail me lineageIdx p).run trN).2.val = trN3.append (TRStE me stNext) := by
    unfold pendingCommitTail logMessageKeyAndStore
    exact run_bind_pair ⟨hsk1, rfl⟩ <| run_bind_pair (run_logEvent_eq evR trN1) <|
      run_bind_pair (run_logEvent_eq evMK trN2) (run_storeLocalState_eq me stNext trN3)
  have h0 : ((pendingCommitTail me lineageIdx (projPendingDecrypt cfg p)).run tr0).1 = some tr03.length ∧
      ((pendingCommitTail me lineageIdx (projPendingDecrypt cfg p)).run tr0).2.val =
        tr03.append (TRStE me (projTRState cfg stNext)) := by
    unfold pendingCommitTail logMessageKeyAndStore; dsimp only [projPendingDecrypt]; rw [← hstNext_proj]
    exact run_bind_pair ⟨hsk2, rfl⟩ <| run_bind_pair (run_logEvent_eq (projTREvent cfg evR) tr01) <|
      run_bind_pair (run_logEvent_eq (projTREvent cfg evMK) tr02)
        (run_storeLocalState_eq me (projTRState cfg stNext) tr03)
  exact ⟨trN3.length, hN.1, by rw [← hr3.len_eq]; exact h0.1, by rw [hN.2, h0.2]; exact traceRel_append_trSt hr3 me hstNext_safe⟩

private theorem sim_pendingCommit {cfg : ProjCfg} {trN tr0 : ExecTrace}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0) (me : Participant)
    (parentStateIdx : Option Nat) {p : PendingDecrypt}
    (hp : PendingDecryptSafe cfg trN tr0 p) :
    ∃ idx : Nat,
      ((p.commit me parentStateIdx).run trN).1 = some idx ∧
      (((projPendingDecrypt cfg p).commit me parentStateIdx).run tr0).1 = some idx ∧
      TraceRel cfg ((p.commit me parentStateIdx).run trN).2.val
        (((projPendingDecrypt cfg p).commit me parentStateIdx).run tr0).2.val := by
  unfold PendingDecrypt.commit
  cases parentStateIdx with
  | some idx => exact sim_pendingCommitTail hM hr me idx hp
  | none =>
    dsimp only [projPendingDecrypt]
    have htl0 := run_traceLength_eq tr0; rw [hr.len_eq] at htl0
    obtain ⟨idx, h1, h2, h3⟩ :=
      sim_pendingCommitTail hM hr me (trN.length + (p.msg.counter.toNat - p.c.index.toNat) + 2) hp
    have hN := run_bind_pair (f := fun len => pendingCommitTail me (len + (p.msg.counter.toNat - p.c.index.toNat) + 2) p)
      (run_traceLength_eq trN) ⟨h1, rfl⟩
    have h0 := run_bind_pair (f := fun len => pendingCommitTail me (len + (p.msg.counter.toNat - p.c.index.toNat) + 2) (projPendingDecrypt cfg p))
      htl0 ⟨h2, rfl⟩
    unfold pendingCommitTail at hN h0; dsimp only [projPendingDecrypt, projTRSignalMsg, projRecvChain] at h0 ⊢
    exact ⟨idx, hN.1, h0.1, by rw [hN.2, h0.2]; exact h3⟩

/-! ## 3. All 9 Reachable Step Simulations + `messageEncryptAbort_ok_false` -/

/-- `messageEncryptAbort` always returns `none` (`ok = false`), so it never occurs in `RunMatchesKeygen`. -/
theorem messageEncryptAbort_ok_false (me : Participant) (stateIdx : Nat) (tr : ExecTrace) :
    (Step.messageEncryptAbort me stateIdx).ok tr = false := by
  unfold Step.ok Step.toInput
  rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability (me, stateIdx) tr]
  dsimp only [DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability, messageEncryptAbort]
  rw [DY.Traceful.run_bind]
  rcases ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr) with ⟨_ | _, tr1⟩
  · rfl
  · dsimp only; rw [DY.Traceful.run_bind]
    rcases (DY.Random.genRand 32).run tr1.val with ⟨_ | _, _⟩
    · rfl
    · dsimp only; rw [DY.Traceful.run_failure]; rfl

/-- Step 1: `.network msg`. -/
theorem sim_network {cfg : ProjCfg} {trN tr0 : ExecTrace} {msg : DY.Bytes}
    (hr : TraceRel cfg trN tr0) (hpre : (Step.network msg).PreCond trN)
    (hd_next : TraceDepthLe cfg.M ((Step.network msg).next trN)) :
    (projStep cfg (.network msg)).PreCond tr0 ∧ (projStep cfg (.network msg)).LocalOk tr0 ∧
    (projStep cfg (.network msg)).ok tr0 = true ∧
    TraceRel cfg ((Step.network msg).next trN) ((projStep cfg (.network msg)).next tr0) := by
  rw [step_network_preCond] at hpre
  have hinv := traceRel_attackerKnows_fwd hr hpre
  refine ⟨by unfold projStep; rw [step_network_preCond]; exact hinv.2.2.2.2, trivial, step_network_ok _ _, ?_⟩
  unfold projStep; rw [step_network_next, step_network_next]
  exact traceRel_append_net hr (termSafe_of_projKnowsInv cfg hinv)
    (net_append_depth (DY.Trace.le_refl _) (by rwa [step_network_next] at hd_next))

private theorem encodeEC_ne_encodeKEM (a b : DY.Bytes) : encodeEC a ≠ encodeKEM b := fun h => by
  have hlit := DY.BytesView.pack_inj.mp (concat_inj h).1
  have h0 : DY.Libsignal.PQXDH.ecKeyType = DY.Libsignal.PQXDH.kemKeyType := by
    have := congrArg (fun x : DY.Literal.Literal.SubF DY.Bytes => x.lit.data[0]?) hlit
    simp at this; exact this
  exact absurd h0 (by decide)

private noncomputable def aliceHandshakeTail (ikA ikB spk pqpk : DY.Bytes)
    (opk : Option DY.Bytes) : Traceful AliceHandshakeOut := do
  let ek ← DY.Random.genRand 32
  guard (!DY.X25519.x25519LowOrder spk)
  guard (opk.all fun o => !DY.X25519.x25519LowOrder o)
  let entropy ← DY.Random.genRand 32
  let (ct, keys) := aliceAgreement ikA ek ikB spk pqpk opk entropy
  pure { ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk, ek := DY.DiffieHellman.dhPk ek, ct, keys }

/-- Step 2: `.aliceStart a b idStateIdx regIdxB h`. -/
theorem sim_aliceStart {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {a b : Participant} {idStateIdx regIdxB : Nat} {h : BundleHandles}
    (hr : TraceRel cfg trN tr0) (hNe : cfg.ks.alice ≠ cfg.ks.bob) (hb : b = cfg.ks.bob)
    (hok : (Step.aliceStart a b idStateIdx regIdxB h).ok trN = true)
    (hNotOt : trN.getMessageSentAt h.pqpkSig ≠ some ProjCfg.extraSigOtB)
    (hd_next : TraceDepthLe cfg.M ((Step.aliceStart a b idStateIdx regIdxB h).next trN)) :
    (projStep cfg (.aliceStart a b idStateIdx regIdxB h)).PreCond tr0 ∧
    (projStep cfg (.aliceStart a b idStateIdx regIdxB h)).LocalOk tr0 ∧
    (projStep cfg (.aliceStart a b idStateIdx regIdxB h)).ok tr0 = true ∧
    TraceRel cfg ((Step.aliceStart a b idStateIdx regIdxB h).next trN)
      ((projStep cfg (.aliceStart a b idStateIdx regIdxB h)).next tr0) ∧
    (∀ i ∈ [h.spk, h.spkSig, h.pqpk, h.pqpkSig] ++ h.opk.toList,
      (trN.getMessageSentAt i).isSome = true) := by
  have hba := baseA_ge22 cfg; have hbl := baseLen_gt19 cfg
  obtain ⟨retIdx, hrun⟩ := stepIn_ok_exists DY.Libsignal.Composed.aliceStart.reachability hok
  have hnextN_eq : (Step.aliceStart a b idStateIdx regIdxB h).next trN = ((aliceStart a b idStateIdx regIdxB h).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, h) trN
  have hnext0_eq : (projStep cfg (.aliceStart a b idStateIdx regIdxB h)).next tr0 = ((aliceStart a b idStateIdx regIdxB h).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.Composed.aliceStart.reachability (a, b, idStateIdx, regIdxB, h) tr0
  dsimp only [DY.Libsignal.Composed.aliceStart.reachability] at hrun; unfold aliceStart at hrun
  obtain ⟨o, hhs1, hhs2, hhs_tr⟩ := run_bind_some hrun; unfold aliceHandshake at hhs1
  unroll_step hhs1 ikA hk1 hk2 hk_tr run_getKey_some hStA
  obtain ⟨⟨ikB, vkB⟩, hl1, hl2, hl_tr⟩ := run_bind_some hk2
  obtain ⟨⟨hon, hIdB⟩, hIdB_tr⟩ := run_lookupIdentity_some hl1; rw [hIdB_tr] at hl2 hl_tr
  unroll_step hl2 spk hr1 hr2 hr_tr1 run_receiveMessage_some hspk_net
  unroll_step hr2 spkSig hr3 hr4 hr_tr2 run_receiveMessage_some hspkSig_net
  unroll_step hr4 pqpk hr5 hr6 hr_tr3 run_receiveMessage_some hpqpk_net
  unroll_step hr6 pqpkSig hr7 hr8 hr_tr4 run_receiveMessage_some hpqpkSig_net
  unroll_unit hr8 hv1 hv2 hv_tr1 run_guard_some hverSpk
  unroll_unit hv2 hv3 hv4 hv_tr2 run_guard_some hverPq
  obtain ⟨opk, hopk_spec, hop2, hop_tr⟩ : ∃ opk : Option DY.Bytes,
      ((∀ i, h.opk = some i → ∃ o', opk = some o' ∧ trN.getMessageSentAt i = some o') ∧
       (h.opk = none → opk = none) ∧ (∀ o', opk = some o' → ProjKnowsInv cfg trN tr0 o')) ∧
      ((aliceHandshakeTail ikA ikB spk pqpk opk).run trN).1 = some o ∧
      ((aliceHandshake a b idStateIdx regIdxB h).run trN).2.val =
        ((aliceHandshakeTail ikA ikB spk pqpk opk).run trN).2.val := by
    have hbase : ((aliceHandshake a b idStateIdx regIdxB h).run trN).2.val =
        ((match h.opk with
          | some i => do let o' ← DY.Network.receiveMessage i; let opk ← pure (some o'); aliceHandshakeTail ikA ikB spk pqpk opk
          | none => do let opk ← pure none; aliceHandshakeTail ikA ikB spk pqpk opk).run trN).2.val := by
      unfold aliceHandshake; rw [hk_tr, hl_tr, hr_tr1, hr_tr2, hr_tr3, hr_tr4, hv_tr1, hv_tr2]; rfl
    cases hop : h.opk with
    | none =>
      rw [hop] at hv4 hbase; dsimp only at hv4 hbase; rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at hv4
      exact ⟨none, ⟨(fun _ hi => nomatch hi), (fun _ => rfl), (fun _ ho => nomatch ho)⟩, hv4,
        hbase.trans (by rw [DY.Traceful.run_bind, DY.Traceful.run_pure])⟩
    | some i =>
      rw [hop] at hv4 hbase; dsimp only at hv4 hbase
      unroll_step hv4 o' ho1 ho2 ho_tr run_receiveMessage_some ho_net
      rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at ho2
      exact ⟨some o', ⟨(fun _ hi => by injection hi with hi; subst hi; exact ⟨o', rfl, ho_net⟩),
        (fun hi => nomatch hi), (fun o'' ho => by injection ho with ho; subst ho; exact traceRel_getMessageSentAt_inv hr ho_net)⟩,
        ho2, hbase.trans (ho_tr.trans (by rw [DY.Traceful.run_bind, DY.Traceful.run_pure]; rfl))⟩
  unfold aliceHandshakeTail at hop2 hop_tr
  unroll_rand hop2 ek hek2 hek_tr 32 trN
  unroll_unit hek2 hlo1 hlo2 hlo_tr1 run_guard_some hloSpk
  unroll_unit hlo2 hlo3 hlo4 hlo_tr2 run_guard_some hloOpk
  unroll_rand hlo4 entropy hent2 hent_tr 32 (trN.append (RndE 32))
  simp only [DY.Traceful.run_pure, Option.some.injEq] at hent2 hent_tr; subst hent2
  have htrN_hs : ((aliceHandshake a b idStateIdx regIdxB h).run trN).2.val = (trN.append (RndE 32)).append (RndE 32) := by
    rw [hop_tr, hek_tr, hlo_tr1, hlo_tr2, hent_tr]
  rw [htrN_hs] at hhs2 hhs_tr; set trN2 := (trN.append (RndE 32)).append (RndE 32)
  unroll_rand hhs2 dhsA hdhs2 hdhs_tr 32 trN2
  have hidA_lt : idStateIdx < baseLen cfg.w.withOpk ∧ (ikA = randTerm 0 32 ∨ ikA = randTerm 5 32) := by
    rcases hr.pqSt_trN idStateIdx _ hStA with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ |
      ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
      injection h' with _ hst' <;> injection hst' with hkind hsk' <;> try cases hkind
    · exact ⟨by omega, Or.inl hsk'⟩
    · exact ⟨by omega, Or.inr hsk'⟩
  have hregB_eq : regIdxB = 6 ∧ ikB = DY.DiffieHellman.dhPk (randTerm 5 32) ∧ vkB = DY.Signature.vk (randTerm 5 32) := by
    rcases hr.idReg_eq regIdxB b ikB vkB hon hIdB with ⟨_, hp, _, _, _⟩ | ⟨rfl, _, rfl, rfl, _⟩
    · exact absurd (hp.symm.trans hb) hNe
    · exact ⟨rfl, rfl, rfl⟩
  have hspk_eq : spkSig = ProjCfg.bobSpkSigTerm ∧ spk = DY.DiffieHellman.dhPk (randTerm 10 32) := by
    rw [hregB_eq.2.2] at hverSpk
    rcases safeTerm_verify_bob_eq_true cfg (traceRel_getMessageSentAt_inv hr hspkSig_net).1 hverSpk with
      ⟨rfl, hm⟩ | ⟨_, hm⟩ | ⟨_, _, hm⟩
    · exact ⟨rfl, (concat_inj hm).2⟩
    · exact absurd hm (encodeEC_ne_encodeKEM _ _)
    · exact absurd hm (encodeEC_ne_encodeKEM _ _)
  have hpqpk_eq : pqpkSig = ProjCfg.bobLrPqSigTerm ∧ pqpk = DY.PQKem.kemPk (randTerm 16 64) := by
    rw [hregB_eq.2.2] at hverPq
    rcases safeTerm_verify_bob_eq_true cfg (traceRel_getMessageSentAt_inv hr hpqpkSig_net).1 hverPq with
      ⟨_, hm⟩ | ⟨rfl, hm⟩ | ⟨_, rfl, _⟩
    · exact absurd hm.symm (encodeEC_ne_encodeKEM _ _)
    · exact ⟨rfl, (concat_inj hm).2⟩
    · exact absurd hpqpkSig_net hNotOt
  set o_val : AliceHandshakeOut :=
    let ag := aliceAgreement ikA (randTerm trN.length 32) ikB spk pqpk opk (randTerm (trN.append (RndE 32)).length 32)
    { ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk, ek := DY.DiffieHellman.dhPk (randTerm trN.length 32), ct := ag.1, keys := ag.2 }
  set stA := initAliceState b (serializedIk o_val.ikA) (serializedIk o_val.ikB)
    (randTerm trN2.length 32) o_val.spk o_val.keys.rk o_val.keys.ck o_val.keys.pqr
  let evAD : PQXDHEvent := .AliceDone a b o_val.ikA o_val.ikB o_val.spk o_val.pqpk o_val.opk o_val.ek o_val.ct o_val.keys
  let evIS : TREvent := .InitSession a b (DY.DiffieHellman.dhPk (randTerm trN2.length 32)) o_val.spk
  set trN3 := trN2.append (RndE 32); set trN4 := trN3.append (NetE o_val.ek); set trN5 := trN4.append (NetE o_val.ct)
  set trN6 := trN5.append (EvE evAD); set trN7 := trN6.append (TREvE evIS)
  set trN8 := trN7.append (CEvE (.HandshakeSession (stA.sessionInfo a) trN5.length)); set trN9 := trN8.append (TRStE a stA)
  have htrN_end : ((aliceStart a b idStateIdx regIdxB h).run trN).2.val = trN9 := by
    unfold aliceStart; rw [hhs_tr, hdhs_tr]
    exact (run_bind_pair (run_sendMessage_eq o_val.ek trN3) <| run_bind_pair (run_sendMessage_eq o_val.ct trN4) <|
      run_bind_pair (run_traceLength_eq trN5) <| run_bind_pair (run_logEvent_eq evAD trN5) <|
      run_bind_pair (run_logEvent_eq evIS trN6) <|
      run_bind_pair (run_logEvent_eq (ComposedEvent.HandshakeSession (stA.sessionInfo a) trN5.length) trN7)
        (run_storeLocalState_eq a stA trN8)).2
  have hr1 := traceRel_append_rnd hr 32; have hr2 := traceRel_append_rnd hr1 32; have hr3 := traceRel_append_rnd hr2 32
  set tr02 := (tr0.append (RndE 32)).append (RndE 32); set tr03 := tr02.append (RndE 32)
  have hek_safe : TermSafe cfg trN3 tr03 (randTerm trN.length 32) := termSafe_randTerm_ge cfg _ _ hr.base_le
  have hent_safe : TermSafe cfg trN3 tr03 (randTerm (trN.append (RndE 32)).length 32) :=
    termSafe_randTerm_ge cfg _ _ (by simp; have := hr.base_le; omega)
  have hdhs_safe : TermSafe cfg trN3 tr03 (randTerm trN2.length 32) :=
    termSafe_randTerm_ge cfg _ _ (by simp [trN2]; have := hr.base_le; omega)
  have hikA_sf : SafeTerm cfg ikA ∧ FillAllowed cfg (·.AttackerKnows trN3) ikA ∧ projTerm cfg ikA = ikA ∧ ikA ≠ randTerm cfg.baseA 32 := by
    rcases hidA_lt.2 with rfl | rfl
    · exact ⟨(termSafe_randTerm_0 cfg trN3 tr03).1, (termSafe_randTerm_0 cfg trN3 tr03).2.2.1,
        projTerm_randTerm cfg 0 32, safeTerm_ne_baseA cfg (termSafe_randTerm_0 cfg trN3 tr03).1⟩
    · exact ⟨safeTerm_randTerm_5 cfg, (fillAllowed_rand cfg _ ⟨5, 32⟩).mpr trivial,
        projTerm_randTerm cfg 5 32, safeTerm_ne_baseA cfg (safeTerm_randTerm_5 cfg)⟩
  have ho_ek_safe : TermSafe cfg trN3 tr03 o_val.ek := termSafe_dhPk cfg hek_safe.1 hek_safe.2.2.1
  have hpqpk_safe : TermSafe cfg trN3 tr03 pqpk := hpqpk_eq.2 ▸ termSafe_bobPqPk cfg trN3 tr03
  have ho_ct_safe : TermSafe cfg trN3 tr03 o_val.ct :=
    ⟨(safeTerm_kemEncap cfg ⟨pqpk, _⟩).mpr ⟨hpqpk_safe.1, hent_safe.1⟩, (noIkB_kemEncap ⟨pqpk, _⟩).mpr trivial,
     (fillAllowed_kemEncap cfg _ ⟨pqpk, _⟩).mpr ⟨hpqpk_safe.2.2.1, hent_safe.2.2.1⟩,
     (encapKnown_kemEncap cfg tr03 ⟨pqpk, _⟩).mpr fun sk hpk hfill => by
       rw [hpqpk_eq.2] at hpk
       exact False.elim <| hfill.1 (congrArg DY.PQKem.Pk.SubF.sk (DY.BytesView.pack_inj.mp hpk)).symm⟩
  have hd_trN9 : TraceDepthLe cfg.M trN9 := by rwa [hnextN_eq, htrN_end] at hd_next
  have hr4 := traceRel_append_net hr3 ho_ek_safe (net_append_depth (tr₁ := trN3) (by trace_le_append) hd_trN9)
  have hr5 := traceRel_append_net hr4 (ts_mono cfg ho_ct_safe) (net_append_depth (tr₁ := trN4) (by trace_le_append) hd_trN9)
  set tr04 := tr03.append (NetE (projTerm cfg o_val.ek)); set tr05 := tr04.append (NetE (projTerm cfg o_val.ct))
  have hikA_pub_safe : TermSafe cfg trN5 tr05 o_val.ikA := ts_mono cfg (termSafe_dhPk cfg hikA_sf.1 hikA_sf.2.1)
  have hikB_pub_safe : TermSafe cfg trN5 tr05 o_val.ikB := by
    dsimp only [o_val]; rw [hregB_eq.2.1]; exact termSafe_bobIk cfg trN5 tr05
  have hspk_safe : TermSafe cfg trN5 tr05 o_val.spk := by
    dsimp only [o_val]; rw [hspk_eq.2]
    exact termSafe_dhPk cfg (termSafe_randTerm_10 cfg trN5 tr05).1 (termSafe_randTerm_10 cfg trN5 tr05).2.2.1
  have hopk_safe : ∀ x, o_val.opk = some x → TermSafe cfg trN5 tr05 x := fun x hx =>
    ts_mono cfg (termSafe_of_projKnowsInv cfg (hopk_spec.2.2 x hx))
  have hss_safe : TermSafe cfg trN5 tr05 (DY.PQKem.kemEncap pqpk (randTerm (trN.append (RndE 32)).length 32)).2 :=
    ⟨(safeTerm_kemSS cfg ⟨pqpk, _⟩).mpr ⟨(ts_mono cfg hpqpk_safe).1, (ts_mono cfg hent_safe).1⟩,
     (noIkB_kemSS ⟨pqpk, _⟩).mpr trivial,
     (fillAllowed_kemSS cfg _ ⟨pqpk, _⟩).mpr ⟨(ts_mono cfg hpqpk_safe).2.2.1, (ts_mono cfg hent_safe).2.2.1⟩,
     (encapKnown_kemSS cfg tr05 ⟨pqpk, _⟩).mpr trivial⟩
  have hkeys_safe : TermSafe cfg trN5 tr05 o_val.keys.rk ∧ TermSafe cfg trN5 tr05 o_val.keys.ck ∧ TermSafe cfg trN5 tr05 o_val.keys.pqr := by
    have hek5 : TermSafe cfg trN5 tr05 (randTerm trN.length 32) := ts_mono cfg hek_safe
    have hikA5_f : FillAllowed cfg (·.AttackerKnows trN5) ikA :=
      fillAllowed_mono cfg (fun _ hk => DY.Bytes.AttackerKnows_le _ _ _ (by trace_le_append) hk) ikA hikA_sf.2.1
    refine termSafe_pqxdhKdf cfg (termSafe_pqxdhIkm cfg
      (termSafe_agree cfg hspk_safe.1 hikA_sf.1 hspk_safe.2.2.1 hikA5_f)
      (termSafe_agree cfg hikB_pub_safe.1 hek5.1 hikB_pub_safe.2.2.1 hek5.2.2.1)
      (termSafe_agree cfg hspk_safe.1 hek5.1 hspk_safe.2.2.1 hek5.2.2.1)
      (fun d hd => by
        cases ho : opk with
        | none => rw [ho] at hd; cases hd
        | some o' =>
          rw [ho, Option.map_some, Option.some.injEq] at hd; subst hd
          have ho5 := hopk_safe o' ho; exact termSafe_agree cfg ho5.1 hek5.1 ho5.2.2.1 hek5.2.2.1)
      hss_safe)
  have hr6 := traceRel_append_pqEv hr5 (ev := evAD)
    ⟨hikA_pub_safe, hikB_pub_safe, hspk_safe, ts_mono cfg hpqpk_safe, hopk_safe, ts_mono cfg ho_ek_safe,
     ts_mono cfg ho_ct_safe, hkeys_safe.1, hkeys_safe.2.1, hkeys_safe.2.2⟩
    (fun _ _ _ _ h => by dsimp only [evAD] at h; cases h)
    (fun _ _ _ _ _ _ _ _ _ _ h => by dsimp only [evAD] at h; cases h)
  set tr06 := tr05.append (EvE (projPQXDHEvent cfg evAD)); set tr07 := tr06.append (TREvE (projTREvent cfg evIS))
  have hdhs6 : TermSafe cfg trN6 tr06 (randTerm trN2.length 32) := ts_mono cfg hdhs_safe
  have hr7 := traceRel_append_trEv hr6 (ev := evIS) ⟨termSafe_dhPk cfg hdhs6.1 hdhs6.2.2.1, ts_mono cfg hspk_safe⟩
  have hdhs7 : TermSafe cfg trN7 tr07 (randTerm trN2.length 32) := ts_mono cfg hdhs6
  have hstA_safe7 : TRStateSafe cfg trN7 tr07 stA := by
    have hcc := termSafe_createChain cfg (ts_mono cfg hkeys_safe.1) (ts_mono cfg hspk_safe) hdhs7
    exact ⟨termSafe_concat cfg (termSafe_literalToBytes cfg _ _ _) (ts_mono cfg hikA_pub_safe),
      termSafe_concat cfg (termSafe_literalToBytes cfg _ _ _) (ts_mono cfg hikB_pub_safe),
      hcc.1, hdhs7, hcc.2, termSafe_concat cfg (termSafe_dhPk cfg hdhs7.1 hdhs7.2.2.1) (ts_mono cfg hkeys_safe.1),
      termSafe_spqrInit cfg (ts_mono cfg hkeys_safe.2.2) (termSafe_literalToBytes cfg _ _ _),
      fun c hc => by dsimp only [stA, initAliceState] at hc; simp only [List.mem_singleton] at hc; subst hc
                     exact ⟨ts_mono cfg hspk_safe, ts_mono cfg hkeys_safe.2.1⟩⟩
  have hr9 := traceRel_append_trSt
    (traceRel_append_cEv hr7 (ev := .HandshakeSession (stA.sessionInfo a) trN5.length) hstA_safe7.2.2.2.2.2.1)
    a (trStateSafe_mono cfg (DY.Trace.append_le _ _) (DY.Trace.append_le _ _) hstA_safe7)
  have hp_spk : projTerm cfg spk = spk := hspk_eq.2.symm ▸ projTerm_dhPk_rand cfg (by omega)
  have hp_ikB : projTerm cfg ikB = ikB := hregB_eq.2.1.symm ▸ projTerm_dhPk_rand cfg (by omega)
  have hp_pqpk : projTerm cfg pqpk = pqpk := hpqpk_eq.2.symm ▸ (projTerm_kemPk_eq_bob_iff cfg _).mpr rfl
  have hek_ne : randTerm trN.length 32 ≠ randTerm cfg.baseA 32 := safeTerm_ne_baseA cfg hek_safe.1
  have ho_proj :
      let ag0 := aliceAgreement ikA (randTerm trN.length 32) ikB spk pqpk (opk.map (projTerm cfg))
        (randTerm (trN.append (RndE 32)).length 32)
      ag0.1 = projTerm cfg o_val.ct ∧ ag0.2 = projHandshakeKeys cfg o_val.keys := by
    dsimp only [aliceAgreement, o_val]; constructor
    · change (DY.PQKem.kemEncap pqpk _).1 = projTerm cfg ({ pk := pqpk, entropy := _ } : DY.PQKem.Encap.SubF DY.Bytes).pack
      rw [projTerm_kemEncap, hp_pqpk, projTerm_randTerm]; rfl
    · rw [projTerm_pqxdhKdf, projTerm_pqxdhIkm, projTerm_agree cfg hikA_sf.2.2.2, projTerm_agree cfg hek_ne,
        projTerm_agree cfg hek_ne, hp_spk, hp_ikB, hikA_sf.2.2.1, projTerm_randTerm]
      congr 1; congr 1
      · cases opk <;> simp [projTerm_agree cfg hek_ne, projTerm_randTerm]
      · change _ = projTerm cfg ({ pk := pqpk, entropy := _ } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack
        rw [projTerm_kemSS, hp_pqpk, projTerm_randTerm]; rfl
  have htr0_run :
      ((aliceStart a b idStateIdx regIdxB h).run tr0).1 =
        some (tr07.append (CEvE (projComposedEvent cfg (.HandshakeSession (stA.sessionInfo a) trN5.length)))).length ∧
      ((aliceStart a b idStateIdx regIdxB h).run tr0).2.val =
        ((tr07.append (CEvE (projComposedEvent cfg (.HandshakeSession (stA.sessionInfo a) trN5.length)))).append
          (TRStE a (projTRState cfg stA))) := by
    have hIdB0 : tr0.getEventAt PQXDHEvent regIdxB = some (.IdentityRegistered b ikB vkB hon) := by
      rw [hr.pqEv_lt regIdxB (by omega), hIdB]; simp only [Option.map_some, projPQXDHEvent, hp_ikB, hregB_eq.2.2, projTerm_vk, projTerm_randTerm]
    have hp_spkSig : projTerm cfg spkSig = spkSig := hspk_eq.1.symm ▸ projTerm_bob_sig cfg (by omega) (by omega) (by decide)
      (fun hm => hm.1 rfl) (by unfold encodeEC DY.Libsignal.TripleRatchet.litByte; rw [projTerm_concat, projTerm_literalToBytes, ← hspk_eq.2, hp_spk])
    have hp_pqSig : projTerm cfg pqpkSig = pqpkSig := hpqpk_eq.1.symm ▸ projTerm_bob_sig cfg (by omega) (by omega) (by decide)
      (fun hm => hm.2.1 rfl) (by unfold encodeKEM DY.Libsignal.TripleRatchet.litByte; rw [projTerm_concat, projTerm_literalToBytes, (projTerm_kemPk_eq_bob_iff cfg _).mpr rfl])
    have hloOpk0 : ((opk.map (projTerm cfg)).all fun o => !DY.X25519.x25519LowOrder o) = true := by
      cases opk with | none => rfl | some o' => simpa [projTerm_x25519LowOrder] using hloOpk
    have hhs0 : ((aliceHandshake a b idStateIdx regIdxB h).run tr0).1 =
        some { ikA := projTerm cfg o_val.ikA, ikB := projTerm cfg o_val.ikB, spk := projTerm cfg o_val.spk,
               pqpk := projTerm cfg o_val.pqpk, opk := o_val.opk.map (projTerm cfg), ek := projTerm cfg o_val.ek,
               ct := projTerm cfg o_val.ct, keys := projHandshakeKeys cfg o_val.keys } ∧
        ((aliceHandshake a b idStateIdx regIdxB h).run tr0).2.val = tr02 := by
      let ag0 := aliceAgreement ikA (randTerm trN.length 32) ikB spk pqpk (opk.map (projTerm cfg))
        (randTerm (trN.append (RndE 32)).length 32)
      let out0 : AliceHandshakeOut :=
        { ikA := DY.DiffieHellman.dhPk ikA, ikB, spk, pqpk, opk := opk.map (projTerm cfg),
          ek := DY.DiffieHellman.dhPk (randTerm trN.length 32), ct := ag0.1, keys := ag0.2 }
      have htail0 : ((aliceHandshakeTail ikA ikB spk pqpk (opk.map (projTerm cfg))).run tr0).1 = some out0 ∧
          ((aliceHandshakeTail ikA ikB spk pqpk (opk.map (projTerm cfg))).run tr0).2.val = tr02 := by
        unfold aliceHandshakeTail
        exact run_bind_pair (run_genRand_rel hr 32) <| run_bind_pair (run_guard_of hloSpk _) <|
          run_bind_pair (run_guard_of hloOpk0 _) <| run_bind_pair (run_genRand_rel hr1 32) (run_pure_eq _ tr02)
      have hhs0_raw : ((aliceHandshake a b idStateIdx regIdxB h).run tr0).1 = some out0 ∧
          ((aliceHandshake a b idStateIdx regIdxB h).run tr0).2.val = tr02 := by
        unfold aliceHandshake
        refine run_bind_pair (run_getKey_of (by rw [hr.pqSt_lt idStateIdx hidA_lt.1]; exact hStA)) <|
          run_bind_pair (run_lookupIdentity_of hIdB0) <|
          run_bind_pair (run_receiveMessage_of (hp_spk ▸ hr.net_proj h.spk spk hspk_net)) <|
          run_bind_pair (run_receiveMessage_of (hp_spkSig ▸ hr.net_proj h.spkSig spkSig hspkSig_net)) <|
          run_bind_pair (run_receiveMessage_of (hp_pqpk ▸ hr.net_proj h.pqpk pqpk hpqpk_net)) <|
          run_bind_pair (run_receiveMessage_of (hp_pqSig ▸ hr.net_proj h.pqpkSig pqpkSig hpqpkSig_net)) <|
          run_bind_pair (run_guard_of hverSpk tr0) <| run_bind_pair (run_guard_of hverPq tr0) ?_
        cases hop : h.opk with
        | none =>
          have hn := hopk_spec.2.1 hop; subst hn
          exact run_bind_pair (run_pure_eq none tr0) htail0
        | some i =>
          obtain ⟨o', rfl, ho_net⟩ := hopk_spec.1 i hop
          exact run_bind_pair (run_receiveMessage_of (hr.net_proj i o' ho_net)) <|
            run_bind_pair (run_pure_eq (some (projTerm cfg o')) tr0) htail0
      refine ⟨hhs0_raw.1.trans ?_, hhs0_raw.2⟩
      congr 1; dsimp only [out0, ag0, o_val]
      rw [projTerm_id_dhPk cfg hikA_sf.2.2.2, hikA_sf.2.2.1, hp_ikB, hp_spk, hp_pqpk,
        projTerm_id_dhPk cfg hek_ne, projTerm_randTerm, ho_proj.1, ho_proj.2]
    have hdhs_ne := safeTerm_ne_baseA cfg hdhs_safe.1
    have hstA_proj : initAliceState b (serializedIk (projTerm cfg o_val.ikA)) (serializedIk (projTerm cfg o_val.ikB))
        (randTerm trN2.length 32) (projTerm cfg o_val.spk) (projHandshakeKeys cfg o_val.keys).rk
        (projHandshakeKeys cfg o_val.keys).ck (projHandshakeKeys cfg o_val.keys).pqr = projTRState cfg stA := by
      unfold stA serializedIk encodeEC DY.Libsignal.TripleRatchet.litByte projHandshakeKeys
      rw [projTerm_initAliceState cfg b hdhs_ne, projTerm_concat, projTerm_concat, projTerm_literalToBytes, projTerm_randTerm]
    have htl := run_traceLength_eq tr05; rw [hr5.len_eq] at htl
    have htr07_eq : tr06.append (TREvE (TREvent.InitSession a b
        (DY.DiffieHellman.dhPk (randTerm trN2.length 32)) (projTerm cfg o_val.spk))) = tr07 := by
      dsimp only [tr07, evIS, projTREvent]; rw [projTerm_id_dhPk cfg hdhs_ne, projTerm_randTerm]
    unfold aliceStart; refine run_bind_pair hhs0 <| run_bind_pair (run_genRand_rel hr2 32) ?_
    dsimp only; rw [hstA_proj]
    exact run_bind_pair (run_sendMessage_eq (projTerm cfg o_val.ek) tr03) <|
      run_bind_pair (run_sendMessage_eq (projTerm cfg o_val.ct) tr04) <| run_bind_pair htl <|
      run_bind_pair (run_logEvent_eq (projPQXDHEvent cfg evAD) tr05) <|
      run_bind_pair (htr07_eq ▸ run_logEvent_eq _ tr06) <|
      run_bind_pair (run_logEvent_eq (projComposedEvent cfg (.HandshakeSession (stA.sessionInfo a) trN5.length)) tr07)
        (run_storeLocalState_eq a (projTRState cfg stA) _)
  refine ⟨stepIn_preCond_of DY.Libsignal.Composed.aliceStart.reachability trivial, trivial,
    stepIn_ok_of_some DY.Libsignal.Composed.aliceStart.reachability htr0_run.1,
    by rw [hnextN_eq, hnext0_eq, htrN_end, htr0_run.2]; exact hr9, fun i hi => ?_⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | rfl | rfl | rfl) | hop
  · simp [hspk_net]
  · simp [hspkSig_net]
  · simp [hpqpk_net]
  · simp [hpqpkSig_net]
  · cases hm : h.opk with
    | none => rw [hm] at hop; cases hop
    | some j =>
      rw [hm, Option.toList_some, List.mem_singleton] at hop; subst hop
      obtain ⟨_, _, ho_net⟩ := hopk_spec.1 i hm; simp [ho_net]

private noncomputable def bobHandshakeTail (a : Participant) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (ikB spkSk pqsk : DY.Bytes) (opkSk : Option DY.Bytes) :
    Traceful BobHandshakeOut := do
  let (ikA, _) ← lookupIdentity a regIdxA
  let ek ← DY.Network.receiveMessage mh.ek
  let ct ← DY.Network.receiveMessage mh.ct
  guard (DY.X25519.isCanonicalKey ek)
  let some keys := bobAgreement ikB spkSk pqsk opkSk ikA ek ct | failure
  pure { ikB := DY.DiffieHellman.dhPk ikB, ikA, spk := DY.DiffieHellman.dhPk spkSk,
         pqpk := DY.PQKem.kemPk pqsk, opk := opkSk.map DY.DiffieHellman.dhPk, ek, ct, spkSk, keys }

/-- Step 3: `.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx`. -/
theorem sim_bobStart {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {b a : Participant} {kh : BobKeyHandles} {regIdxA : Nat} {mh : PreKeyMsgHandles}
    {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hM : 2 ≤ cfg.M) (hr : TraceRel cfg trN tr0) (hNe : cfg.ks.alice ≠ cfg.ks.bob) (hb : b = cfg.ks.bob)
    (hpqLr : ((getKey cfg.ks.bob kh.pqspk .pqPrekey).run trN).1 = some (randTerm 16 64))
    (hok : (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).ok trN = true)
    (hd_next : TraceDepthLe cfg.M ((Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next trN)) :
    (projStep cfg (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)).PreCond tr0 ∧
    (projStep cfg (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)).LocalOk tr0 ∧
    (projStep cfg (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)).ok tr0 = true ∧
    TraceRel cfg ((Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next trN)
      ((projStep cfg (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)).next tr0) ∧
    (∀ i ∈ [mh.ek, mh.ct, mh.msg], (trN.getMessageSentAt i).isSome = true) ∧
    (∃ rawMsg msg, trN.getMessageSentAt mh.msg = some rawMsg ∧
      parseTrSignalMsg rawMsg = some msg ∧
      parseTrSignalMsg (projTerm cfg rawMsg) = some (projTRSignalMsg cfg msg) ∧
      ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)) := by
  have hM1 : 1 ≤ cfg.M := by omega
  have hba := baseA_ge22 cfg; have hbl := baseLen_gt19 cfg
  obtain ⟨retIdx, hrun⟩ := stepIn_ok_exists DY.Libsignal.Composed.bobStart.reachability hok
  have hnextN_eq : (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next trN =
      ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx) trN
  have hnext0_eq : (projStep cfg (.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx)).next tr0 =
      ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx) tr0
  have hd_trN : TraceDepthLe cfg.M trN := traceDepthLe_of_le (by rw [hnextN_eq]; exact run_le _ trN) hd_next
  dsimp only [DY.Libsignal.Composed.bobStart.reachability] at hrun; unfold bobStart at hrun
  obtain ⟨o, hhs1, hhs2, hhs_tr⟩ := run_bind_some hrun; unfold bobHandshake at hhs1
  unroll_step hhs1 ikB hk1 hk2 hk_tr1 run_getKey_some hStIk
  unroll_step hk2 spkSk hk3 hk4 hk_tr2 run_getKey_some hStSpk
  unroll_step hk4 pqsk hk5 hk6 hk_tr3 run_getKey_some hStPq
  obtain ⟨opkSk, hopk_spec, hop2, hop_tr⟩ : ∃ opkSk : Option DY.Bytes,
      ((∀ i, kh.opk = some i → ∃ s, opkSk = some s ∧ i = 24 ∧ cfg.w.withOpk = true ∧ s = randTerm 22 32 ∧
        trN.getLocalStateAt PQXDHState i = some ⟨b, { kind := .oneTimePrekey, sk := s }⟩) ∧
       (kh.opk = none → opkSk = none)) ∧
      ((bobHandshakeTail a regIdxA mh ikB spkSk pqsk opkSk).run trN).1 = some o ∧
      ((bobHandshake b a kh regIdxA mh.ek mh.ct).run trN).2.val =
        ((bobHandshakeTail a regIdxA mh ikB spkSk pqsk opkSk).run trN).2.val := by
    have hbase : ((bobHandshake b a kh regIdxA mh.ek mh.ct).run trN).2.val =
        ((match kh.opk with
          | some i => do let s ← getKey b i .oneTimePrekey; let opkSk ← pure (some s); bobHandshakeTail a regIdxA mh ikB spkSk pqsk opkSk
          | none => do let opkSk ← pure none; bobHandshakeTail a regIdxA mh ikB spkSk pqsk opkSk).run trN).2.val := by
      unfold bobHandshake; rw [hk_tr1, hk_tr2, hk_tr3]; rfl
    cases hop : kh.opk with
    | none =>
      rw [hop] at hk6 hbase; dsimp only at hk6 hbase; rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at hk6
      exact ⟨none, ⟨(fun _ hi => nomatch hi), (fun _ => rfl)⟩, hk6, hbase.trans (by rw [DY.Traceful.run_bind, DY.Traceful.run_pure])⟩
    | some i =>
      rw [hop] at hk6 hbase; dsimp only at hk6 hbase
      unroll_step hk6 s hs1 hs2 hs_tr run_getKey_some hStOpk
      rw [DY.Traceful.run_bind, DY.Traceful.run_pure] at hs2
      have ⟨hi24, hw, hs22⟩ : i = 24 ∧ cfg.w.withOpk = true ∧ s = randTerm 22 32 := by
        rcases hr.pqSt_trN i _ hStOpk with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ |
          ⟨hw, rfl, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
          injection h' with _ hst' <;> injection hst' with hknd hsk' <;> try cases hknd
        exact ⟨rfl, hw, hsk'⟩
      exact ⟨some s, ⟨(fun _ hi => by injection hi with hi; subst hi; exact ⟨s, rfl, hi24, hw, hs22, hStOpk⟩),
        (fun hi => nomatch hi)⟩, hs2, hbase.trans (hs_tr.trans (by rw [DY.Traceful.run_bind, DY.Traceful.run_pure]; rfl))⟩
  unfold bobHandshakeTail at hop2 hop_tr
  obtain ⟨⟨ikA, vkA⟩, hl1, hl2, hl_tr⟩ := run_bind_some hop2
  obtain ⟨⟨hon, hIdA⟩, hIdA_tr⟩ := run_lookupIdentity_some hl1; rw [hIdA_tr] at hl2 hl_tr
  unroll_step hl2 ek hek1 hek2 hek_tr run_receiveMessage_some hek_net
  unroll_step hek2 ct hct1 hct2 hct_tr run_receiveMessage_some hct_net
  unroll_unit hct2 hcan1 hcan2 hcan_tr run_guard_some hcan
  cases hba_res : bobAgreement ikB spkSk pqsk opkSk ikA ek ct with
  | none => rw [hba_res, DY.Traceful.run_failure] at hcan2; cases hcan2
  | some keys =>
    rw [hba_res] at hcan2 hcan_tr; simp only [DY.Traceful.run_pure, Option.some.injEq] at hcan2 hcan_tr; subst hcan2
    have hhs_tr_eq : ((bobHandshake b a kh regIdxA mh.ek mh.ct).run trN).2.val = trN := by
      rw [hop_tr, hl_tr, hek_tr, hct_tr, hba_res]; exact hcan_tr
    rw [hhs_tr_eq] at hhs2 hhs_tr
    have hikB_eq : kh.ik = 9 ∧ ikB = randTerm 5 32 := by
      rcases hr.pqSt_trN kh.ik _ hStIk with ⟨_, h'⟩ | ⟨hik, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ |
        ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
        injection h' with hp' hst' <;> injection hst' with hknd hsk' <;> try cases hknd
      · exact absurd (hp'.symm.trans hb) hNe
      · exact ⟨hik, hsk'⟩
    have hspk_eq : kh.spk = 13 ∧ spkSk = randTerm 10 32 := by
      rcases hr.pqSt_trN kh.spk _ hStSpk with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨hspk, h'⟩ | ⟨_, h'⟩ |
        ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
        injection h' with hp' hst' <;> injection hst' with hknd hsk' <;> try cases hknd
      · exact ⟨hspk, hsk'⟩
      · exact absurd (hp'.symm.trans hb) hNe
    have hpqsk_eq : kh.pqspk = 19 ∧ pqsk = randTerm 16 64 := by
      have h1 : pqsk = randTerm 16 64 := by rw [hb] at hk5; rw [hpqLr] at hk5; injection hk5 with h; exact h.symm
      rcases hr.pqSt_trN kh.pqspk _ hStPq with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨hpq, h'⟩ |
        ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;>
        injection h' with hp' hst' <;> injection hst' with hknd hsk' <;> try cases hknd
      · exact ⟨hpq, h1⟩
      · exact absurd (hsk'.symm.trans h1) (randTerm_ne_of_ts_ne (by decide))
      · exact absurd (hp'.symm.trans hb) hNe
    have hregA_eq : regIdxA < baseLen cfg.w.withOpk ∧
        (ikA = DY.DiffieHellman.dhPk (randTerm 0 32) ∨ ikA = DY.DiffieHellman.dhPk (randTerm 5 32)) ∧
        projTerm cfg ikA = ikA := by
      rcases hr.idReg_eq regIdxA a ikA vkA hon hIdA with ⟨rfl, _, rfl, _, _⟩ | ⟨rfl, _, rfl, _, _⟩
      · exact ⟨by omega, Or.inl rfl, projTerm_dhPk_rand cfg (by omega)⟩
      · exact ⟨by omega, Or.inr rfl, projTerm_dhPk_rand cfg (by omega)⟩
    obtain ⟨msg, hrm1, hrm2, hrm_tr⟩ := run_bind_some hhs2
    obtain ⟨⟨rawMsg, hraw_net, hp_msg, hver_msg⟩, hrm_t⟩ := run_receiveSignalMsg_some hrm1; rw [hrm_t] at hrm2 hrm_tr
    set st0 := initBobState a (serializedIk (DY.DiffieHellman.dhPk ikB)) (serializedIk ikA) spkSk msg.ratchetKey keys.rk keys.ck keys.pqr
    obtain ⟨pending, hdec1, hdec2, hdec_tr⟩ := run_bind_some hrm2
    have hmsg_safe := termSafe_parseTrSignalMsg cfg hp_msg (termSafe_of_msg hr hraw_net)
    have hmsg_dep := parseTrSignalMsg_termDepth_lt hp_msg
    have hraw_dep := hd_trN.1 mh.msg rawMsg hraw_net
    have hek_safe := termSafe_of_msg hr hek_net; have hct_safe := termSafe_of_msg hr hct_net
    have hikB_pub_safe : TermSafe cfg trN tr0 (DY.DiffieHellman.dhPk ikB) := hikB_eq.2.symm ▸ termSafe_bobIk cfg trN tr0
    have hikA_pub_safe : TermSafe cfg trN tr0 ikA := hregA_eq.2.1.elim
      (· ▸ termSafe_dhPk cfg (termSafe_randTerm_0 cfg trN tr0).1 (termSafe_randTerm_0 cfg trN tr0).2.2.1)
      (· ▸ termSafe_bobIk cfg trN tr0)
    have hspk_safe : TermSafe cfg trN tr0 spkSk := hspk_eq.2.symm ▸ termSafe_randTerm_10 cfg trN tr0
    have hkeys_safe : TermSafe cfg trN tr0 keys.rk ∧ TermSafe cfg trN tr0 keys.ck ∧ TermSafe cfg trN tr0 keys.pqr := by
      unfold bobAgreement at hba_res; simp only [Option.pure_def, Option.some.injEq] at hba_res; subst hba_res
      refine termSafe_pqxdhKdf cfg (termSafe_pqxdhIkm cfg
        (termSafe_agree cfg hikA_pub_safe.1 hspk_safe.1 hikA_pub_safe.2.2.1 hspk_safe.2.2.1)
        (termSafe_agree cfg hek_safe.1 (hikB_eq.2.symm ▸ safeTerm_randTerm_5 cfg) hek_safe.2.2.1 (hikB_eq.2.symm ▸ (fillAllowed_rand cfg _ ⟨5, 32⟩).mpr trivial))
        (termSafe_agree cfg hek_safe.1 hspk_safe.1 hek_safe.2.2.1 hspk_safe.2.2.1)
        (fun d hd => by
          cases hop : kh.opk with
          | none => rw [hopk_spec.2 hop] at hd; cases hd
          | some i =>
            obtain ⟨_, hs_eq, _, hw, rfl, _⟩ := hopk_spec.1 i hop
            rw [hs_eq, Option.map_some, Option.some.injEq] at hd; subst hd
            have h22 := termSafe_randTerm_22 cfg trN tr0 hw
            exact termSafe_agree cfg hek_safe.1 h22.1 hek_safe.2.2.1 h22.2.2.1)
        (hpqsk_eq.2.symm ▸ termSafe_bobKemSS cfg hct_safe))
    have hst0_safe : TRStateSafe cfg trN tr0 st0 :=
      ⟨termSafe_concat cfg (termSafe_literalToBytes cfg _ _ _) hikB_pub_safe,
       termSafe_concat cfg (termSafe_literalToBytes cfg _ _ _) hikA_pub_safe,
       hkeys_safe.1, hspk_safe, hkeys_safe.2.1,
       termSafe_concat cfg (termSafe_normalizeX25519Key cfg hmsg_safe.2.2.1) hkeys_safe.1,
       termSafe_spqrInit cfg hkeys_safe.2.2 (termSafe_literalToBytes cfg _ _ _), fun _ hc => by cases hc⟩
    have hd_after_dec : TraceDepthLe cfg.M ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run trN).2.val :=
      traceDepthLe_of_le (by rw [hnextN_eq]; unfold bobStart; rw [hhs_tr, hrm_tr, hdec_tr]; exact run_le _ _) hd_next
    have ⟨hdec0_1, hr_dec, hpend_safe, hmac_trunc⟩ :=
      sim_decryptInMemory hM1 hr hst0_safe (fun _ hc => by cases hc) hmsg_safe (by omega) hdec1 hd_after_dec
    set trN_d := ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run trN).2.val
    set tr0_d := ((decryptInMemory (projTRState cfg st0) (projTRSignalMsg cfg msg) pqIdx spqrMsgIdx).run tr0).2.val
    set trN_o : ExecTrace := match opkSk.map DY.DiffieHellman.dhPk with | some k => trN_d.append (EvE (.OPKUsed b k)) | none => trN_d
    set tr0_o : ExecTrace := match (opkSk.map DY.DiffieHellman.dhPk).map (projTerm cfg) with | some k => tr0_d.append (EvE (.OPKUsed b k)) | none => tr0_d
    have hopu : TraceRel cfg trN_o tr0_o ∧ trN_d ≤ trN_o ∧ tr0_d ≤ tr0_o ∧
        (∀ k, opkSk.map DY.DiffieHellman.dhPk = some k → (!DY.Libsignal.PQXDH.opkUsedB trN_d b k) = true) ∧
        (∀ k, (opkSk.map DY.DiffieHellman.dhPk).map (projTerm cfg) = some k → (!DY.Libsignal.PQXDH.opkUsedB tr0_d b k) = true) := by
      cases hop : kh.opk with
      | none =>
        have hn := hopk_spec.2 hop; simp only [trN_o, tr0_o, hn, Option.map_none]
        exact ⟨hr_dec, DY.Trace.le_refl _, DY.Trace.le_refl _, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
      | some i =>
        obtain ⟨_, hs_eq, _, hw, rfl, _⟩ := hopk_spec.1 i hop
        have hnu : (!DY.Libsignal.PQXDH.opkUsedB trN_d b (DY.DiffieHellman.dhPk (randTerm 22 32))) = true := by
          rw [hs_eq] at hdec2; exact (run_guardTrace_some (run_bind_some hdec2).choose_spec.1).1
        have h22 := termSafe_randTerm_22 cfg trN_d tr0_d hw
        have hopk_pk_safe : TermSafe cfg trN_d tr0_d (DY.DiffieHellman.dhPk (randTerm 22 32)) :=
          termSafe_dhPk cfg h22.1 h22.2.2.1
        have hnu0 : (!DY.Libsignal.PQXDH.opkUsedB tr0_d b (projTerm cfg (DY.DiffieHellman.dhPk (randTerm 22 32)))) = true := by
          rw [traceRel_opkUsedB hM1 hr_dec hd_after_dec b hopk_pk_safe.1
            (by unfold randTerm; rw [termDepth_dhPk, termDepth_rand]; omega)]; exact hnu
        have hr_opu := traceRel_append_pqEv hr_dec (ev := .OPKUsed b (DY.DiffieHellman.dhPk (randTerm 22 32))) hopk_pk_safe
          (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
        simp only [trN_o, tr0_o, hs_eq, Option.map_some, Option.some.injEq]
        exact ⟨hr_opu, DY.Trace.append_le _ _, DY.Trace.append_le _ _, fun _ hk => hk ▸ hnu, fun _ hk => hk ▸ hnu0⟩
    have hleN0_o := DY.Trace.le_trans _ _ _ (run_le _ trN) hopu.2.1
    have hle00_o := DY.Trace.le_trans _ _ _ (run_le _ tr0) hopu.2.2.1
    let evBD : PQXDHEvent := .BobDone b a (DY.DiffieHellman.dhPk ikB) ikA (DY.DiffieHellman.dhPk spkSk)
      (DY.PQKem.kemPk pqsk) (opkSk.map DY.DiffieHellman.dhPk) ek ct keys
    have hbd_safe : PQXDHEventSafe cfg trN_o tr0_o evBD :=
      ⟨termSafe_mono cfg hleN0_o hle00_o hikB_pub_safe, termSafe_mono cfg hleN0_o hle00_o hikA_pub_safe,
       termSafe_dhPk cfg (termSafe_mono cfg hleN0_o hle00_o hspk_safe).1 (termSafe_mono cfg hleN0_o hle00_o hspk_safe).2.2.1,
       hpqsk_eq.2.symm ▸ termSafe_bobPqPk cfg trN_o tr0_o,
       fun x hx => by
         cases hop : kh.opk with
         | none => rw [hopk_spec.2 hop] at hx; cases hx
         | some i =>
           obtain ⟨_, hs_eq, _, hw, rfl, _⟩ := hopk_spec.1 i hop
           rw [hs_eq, Option.map_some, Option.some.injEq] at hx; subst hx
           have h22 := termSafe_randTerm_22 cfg trN_o tr0_o hw; exact termSafe_dhPk cfg h22.1 h22.2.2.1,
       termSafe_mono cfg hleN0_o hle00_o hek_safe, termSafe_mono cfg hleN0_o hle00_o hct_safe,
       termSafe_mono cfg hleN0_o hle00_o hkeys_safe.1, termSafe_mono cfg hleN0_o hle00_o hkeys_safe.2.1,
       termSafe_mono cfg hleN0_o hle00_o hkeys_safe.2.2⟩
    have hr_bd := traceRel_append_pqEv hopu.1 (ev := evBD) hbd_safe
      (fun _ _ _ _ h => by dsimp only [evBD] at h; cases h)
      (fun _ _ _ _ _ _ _ _ _ _ h => by dsimp only [evBD] at h; injection h with _ _ _ _ _ hpq; rw [← hpq, hpqsk_eq.2])
    set trN_bd := trN_o.append (EvE evBD); set tr0_bd := tr0_o.append (EvE (projPQXDHEvent cfg evBD))
    have hpend_bd : PendingDecryptSafe cfg trN_bd tr0_bd pending :=
      pendingDecryptSafe_mono cfg (DY.Trace.le_trans _ _ _ hopu.2.1 (DY.Trace.append_le _ _))
        (DY.Trace.le_trans _ _ _ hopu.2.2.1 (DY.Trace.append_le _ _)) hpend_safe
    have ⟨hrat1, hrat2, hr_rat⟩ := sim_pendingLogRatchet hr_bd b hpend_bd
    let evHS : ComposedEvent := .HandshakeSession (pending.st.sessionInfo b) trN_o.length
    have hr_hs := traceRel_append_cEv hr_rat (ev := evHS) (termSafe_mono cfg (run_le _ _) (run_le _ _) hpend_bd.hst.2.2.2.2.2.1)
    obtain ⟨cIdx, hc1, hc2, hr_fin⟩ := sim_pendingCommit hM1 hr_hs b none
      (pendingDecryptSafe_mono cfg (DY.Trace.le_trans _ _ _ (run_le _ _) (DY.Trace.append_le _ _))
        (DY.Trace.le_trans _ _ _ (run_le _ _) (DY.Trace.append_le _ _)) hpend_bd)
    have hhs0 :
        ((bobHandshake b a kh regIdxA mh.ek mh.ct).run tr0).1 =
          some { ikB := projTerm cfg (DY.DiffieHellman.dhPk ikB), ikA := projTerm cfg ikA,
                 spk := projTerm cfg (DY.DiffieHellman.dhPk spkSk), pqpk := projTerm cfg (DY.PQKem.kemPk pqsk),
                 opk := (opkSk.map DY.DiffieHellman.dhPk).map (projTerm cfg), ek := projTerm cfg ek,
                 ct := projTerm cfg ct, spkSk := projTerm cfg spkSk, keys := projHandshakeKeys cfg keys } ∧
        ((bobHandshake b a kh regIdxA mh.ek mh.ct).run tr0).2.val = tr0 := by
      have hIdA0 : tr0.getEventAt PQXDHEvent regIdxA = some (.IdentityRegistered a ikA (projTerm cfg vkA) hon) := by
        rw [hr.pqEv_lt regIdxA hregA_eq.1, hIdA]; simp [projPQXDHEvent, hregA_eq.2.2]
      have hba0 : bobAgreement ikB spkSk pqsk opkSk ikA (projTerm cfg ek) (projTerm cfg ct) = some (projHandshakeKeys cfg keys) := by
        unfold bobAgreement at hba_res ⊢; simp only [Option.pure_def, Option.some.injEq] at hba_res ⊢
        rw [← hba_res, projTerm_pqxdhKdf, projTerm_pqxdhIkm,
          projTerm_agree cfg (safeTerm_ne_baseA cfg hspk_safe.1),
          projTerm_agree cfg (hikB_eq.2.symm ▸ safeTerm_ne_baseA cfg (safeTerm_randTerm_5 cfg)),
          projTerm_agree cfg (safeTerm_ne_baseA cfg hspk_safe.1), hregA_eq.2.2,
          show projTerm cfg ikB = ikB by rw [hikB_eq.2, projTerm_randTerm],
          show projTerm cfg spkSk = spkSk by rw [hspk_eq.2, projTerm_randTerm]]
        congr 1; congr 1
        · cases hop : kh.opk with
          | none => rw [hopk_spec.2 hop]; rfl
          | some i =>
            obtain ⟨_, rfl, _, hw, rfl, _⟩ := hopk_spec.1 i hop
            have hba32 : cfg.baseA = 32 := by unfold ProjCfg.baseA; simp [hw]
            simp [projTerm_agree cfg (randTerm_ne_of_ts_ne (by omega : 22 ≠ cfg.baseA)), projTerm_randTerm]
        · rw [hpqsk_eq.2]; have hdec := projTerm_kemDecap_bob cfg ct
          have hrej : projTerm cfg (DY.PQKem.kemRejKey (randTerm 16 64) ct) = DY.PQKem.kemRejKey (randTerm 16 64) (projTerm cfg ct) := by
            change projTerm cfg ({ sk := randTerm 16 64, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack = _
            rw [projTerm_kemRej]; simp [show ¬ isFillKemRej cfg (randTerm 16 64) from fun hm => hm.1 rfl, projTerm_randTerm]; rfl
          cases hd_c : (DY.PQKem.kemDecap (randTerm 16 64) ct : Option DY.Bytes) <;>
            simp [hd_c, DY.Libsignal.PQXDH.errToOption, ← hdec, hrej] at *
      have hp_opk : (opkSk.map DY.DiffieHellman.dhPk).map (projTerm cfg) = opkSk.map DY.DiffieHellman.dhPk := by
        cases hop : kh.opk with
        | none => rw [hopk_spec.2 hop]; rfl
        | some i =>
          obtain ⟨_, rfl, _, hw, rfl, _⟩ := hopk_spec.1 i hop
          have hba32 : cfg.baseA = 32 := by unfold ProjCfg.baseA; simp [hw]
          simp only [Option.map_some, Option.some.injEq]; exact projTerm_dhPk_rand cfg (by omega)
      let outB : BobHandshakeOut :=
        { ikB := DY.DiffieHellman.dhPk ikB, ikA, spk := DY.DiffieHellman.dhPk spkSk,
          pqpk := DY.PQKem.kemPk pqsk, opk := opkSk.map DY.DiffieHellman.dhPk,
          ek := projTerm cfg ek, ct := projTerm cfg ct, spkSk, keys := projHandshakeKeys cfg keys }
      have htail0 : ((bobHandshakeTail a regIdxA mh ikB spkSk pqsk opkSk).run tr0).1 = some outB ∧
          ((bobHandshakeTail a regIdxA mh ikB spkSk pqsk opkSk).run tr0).2.val = tr0 := by
        unfold bobHandshakeTail
        refine run_bind_pair (run_lookupIdentity_of hIdA0) <|
          run_bind_pair (run_receiveMessage_of (hr.net_proj mh.ek ek hek_net)) <|
          run_bind_pair (run_receiveMessage_of (hr.net_proj mh.ct ct hct_net)) <|
          run_bind_pair (run_guard_of (by rw [projTerm_isCanonicalKey]; exact hcan) tr0) ?_
        rw [hba0]; exact run_pure_eq _ tr0
      have hhs0_raw : ((bobHandshake b a kh regIdxA mh.ek mh.ct).run tr0).1 = some outB ∧
          ((bobHandshake b a kh regIdxA mh.ek mh.ct).run tr0).2.val = tr0 := by
        unfold bobHandshake
        refine run_bind_pair (run_getKey_of (by rw [hr.pqSt_lt kh.ik (by omega)]; exact hStIk)) <|
          run_bind_pair (run_getKey_of (by rw [hr.pqSt_lt kh.spk (by omega)]; exact hStSpk)) <|
          run_bind_pair (run_getKey_of (by rw [hr.pqSt_lt kh.pqspk (by omega)]; exact hStPq)) ?_
        cases hop : kh.opk with
        | none =>
          have hn := hopk_spec.2 hop; subst hn
          exact run_bind_pair (run_pure_eq none tr0) htail0
        | some i =>
          obtain ⟨_, rfl, rfl, hw, rfl, hStOpk⟩ := hopk_spec.1 i hop
          have hlt24 : 24 < baseLen cfg.w.withOpk := by unfold baseLen; simp [hw]
          exact run_bind_pair (run_getKey_of (by rw [hr.pqSt_lt 24 hlt24]; exact hStOpk)) <|
            run_bind_pair (run_pure_eq (some (randTerm 22 32)) tr0) htail0
      refine ⟨hhs0_raw.1.trans ?_, hhs0_raw.2⟩
      congr 1; dsimp only [outB]
      rw [hikB_eq.2, projTerm_dhPk_rand cfg (by omega), hregA_eq.2.2,
        hspk_eq.2, projTerm_dhPk_rand cfg (by omega),
        hpqsk_eq.2, (projTerm_kemPk_eq_bob_iff cfg _).mpr rfl, hp_opk, projTerm_randTerm]
    have hst0_proj : initBobState a (serializedIk (projTerm cfg (DY.DiffieHellman.dhPk ikB)))
        (serializedIk (projTerm cfg ikA)) (projTerm cfg spkSk) (projTRSignalMsg cfg msg).ratchetKey
        (projHandshakeKeys cfg keys).rk (projHandshakeKeys cfg keys).ck (projHandshakeKeys cfg keys).pqr = projTRState cfg st0 := by
      unfold st0 serializedIk encodeEC DY.Libsignal.TripleRatchet.litByte projHandshakeKeys projTRSignalMsg
      rw [projTerm_initBobState, projTerm_concat, projTerm_concat, projTerm_literalToBytes]
    have htl0 := run_traceLength_eq tr0_o; rw [hopu.1.len_eq] at htl0
    let fN : Traceful Nat := do
      let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
      DY.ProtocolEvent.logEvent evBD
      pending.logRatchet b
      DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (pending.st.sessionInfo b) doneIdx)
      pending.commit b none
    let f0 : Traceful Nat := do
      let doneIdx ← DY.Libsignal.TripleRatchet.traceLength
      DY.ProtocolEvent.logEvent (projPQXDHEvent cfg evBD)
      (projPendingDecrypt cfg pending).logRatchet b
      DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession ((projPendingDecrypt cfg pending).st.sessionInfo b) doneIdx)
      (projPendingDecrypt cfg pending).commit b none
    have hN_tail : (fN.run trN_o).1 = some cIdx ∧
        (fN.run trN_o).2.val = ((pending.commit b none).run (((pending.logRatchet b).run trN_bd).2.val.append (CEvE evHS))).2.val :=
      run_bind_pair (run_traceLength_eq trN_o) <| run_bind_pair (run_logEvent_eq evBD trN_o) <|
        run_bind_pair ⟨hrat1, rfl⟩ <| run_bind_pair (run_logEvent_eq evHS _) ⟨hc1, rfl⟩
    have h0_tail : (f0.run tr0_o).1 = some cIdx ∧
        (f0.run tr0_o).2.val = (((projPendingDecrypt cfg pending).commit b none).run
          ((((projPendingDecrypt cfg pending).logRatchet b).run tr0_bd).2.val.append (CEvE (projComposedEvent cfg evHS)))).2.val :=
      run_bind_pair htl0 <| run_bind_pair (run_logEvent_eq (projPQXDHEvent cfg evBD) tr0_o) <|
        run_bind_pair ⟨hrat2, rfl⟩ <| run_bind_pair (run_logEvent_eq (projComposedEvent cfg evHS) _) ⟨hc2, rfl⟩
    have hN_full : ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run trN).2.val =
        ((pending.commit b none).run (((pending.logRatchet b).run trN_bd).2.val.append (CEvE evHS))).2.val := by
      unfold bobStart; rw [hhs_tr, hrm_tr, hdec_tr]; dsimp only [fN, evBD] at hN_tail ⊢
      cases hop : opkSk with
      | none =>
        rw [show trN_o = trN_d by simp [trN_o, hop]] at hN_tail
        simp only [hop, Option.map_none] at hN_tail ⊢; exact hN_tail.2
      | some s =>
        have hgt := run_guardTrace_of (p := fun t => !DY.Libsignal.PQXDH.opkUsedB t b (DY.DiffieHellman.dhPk s))
          (hopu.2.2.2.1 _ (by rw [hop]; rfl))
        rw [show trN_o = trN_d.append (EvE (.OPKUsed b (DY.DiffieHellman.dhPk s))) by simp [trN_o, hop]] at hN_tail
        simp only [hop, Option.map_some] at hN_tail ⊢
        exact (run_bind_pair hgt <| run_bind_pair (run_logEvent_eq _ trN_d) hN_tail).2
    have h0_full : ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr0).1 = some cIdx ∧
        ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr0).2.val =
          (((projPendingDecrypt cfg pending).commit b none).run
            ((((projPendingDecrypt cfg pending).logRatchet b).run tr0_bd).2.val.append (CEvE (projComposedEvent cfg evHS)))).2.val := by
      unfold bobStart
      refine run_bind_pair hhs0 <| run_bind_pair (run_receiveSignalMsg_of (hr.net_proj mh.msg rawMsg hraw_net)
        (projTerm_parseTrSignalMsg_of_trunc8_kdf cfg hp_msg hmac_trunc) hver_msg) ?_
      dsimp only; rw [hst0_proj]; refine run_bind_pair ⟨hdec0_1, rfl⟩ ?_
      dsimp only [f0, evBD, projPQXDHEvent] at h0_tail ⊢
      cases hop : opkSk with
      | none =>
        rw [show tr0_o = tr0_d by simp [tr0_o, hop]] at h0_tail
        simp only [hop, Option.map_none] at h0_tail ⊢; exact h0_tail
      | some s =>
        have hgt0 := run_guardTrace_of (p := fun t => !DY.Libsignal.PQXDH.opkUsedB t b (projTerm cfg (DY.DiffieHellman.dhPk s)))
          (hopu.2.2.2.2 _ (by rw [hop]; rfl))
        rw [show tr0_o = tr0_d.append (EvE (.OPKUsed b (projTerm cfg (DY.DiffieHellman.dhPk s)))) by simp [tr0_o, hop]] at h0_tail
        simp only [hop, Option.map_some] at h0_tail ⊢
        exact run_bind_pair hgt0 <| run_bind_pair (run_logEvent_eq _ tr0_d) h0_tail
    refine ⟨stepIn_preCond_of DY.Libsignal.Composed.bobStart.reachability trivial, trivial,
      stepIn_ok_of_some DY.Libsignal.Composed.bobStart.reachability h0_full.1,
      by rw [hnextN_eq, hnext0_eq, hN_full, h0_full.2]; exact hr_fin,
      fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                     rcases hi with rfl | rfl | rfl <;> simp [hek_net, hct_net, hraw_net],
      ⟨rawMsg, msg, hraw_net, hp_msg, projTerm_parseTrSignalMsg_of_trunc8_kdf cfg hp_msg hmac_trunc, hmac_trunc⟩⟩

/-- Parsing an honest `trHonestWireMsg ++ computeMac` frame recovers its fields verbatim. -/
theorem parseTrSignalMsg_trHonestWireMsg_computeMac
    (rk_s : DY.Bytes) (ns_s pn_s : UInt32) (ct_s pqMsg_s macKey myIk peerIk : DY.Bytes) :
    let wire_s := trHonestWireMsg rk_s ns_s pn_s ct_s pqMsg_s
    let mac_s := computeMac macKey myIk peerIk wire_s
    parseTrSignalMsg (DY.Concat.concat wire_s mac_s) =
      some { wire := wire_s, mac := mac_s, version := messageVersion, ratchetKey := rk_s,
             counter := ns_s, ciphertext := ct_s, pqRatchet := pqMsg_s } := by
  intro wire_s mac_s; unfold parseTrSignalMsg
  have hmac_len : mac_s.length = DY.Trunc.trunc8Length := by
    simp only [mac_s, computeMac, DY.Libsignal.TripleRatchet.hmac, DY.Trunc.length_trunc8, kdfExtract_length, DY.Trunc.trunc8Length]; rfl
  rw [show (DY.Concat.concat wire_s mac_s).length - DY.Trunc.trunc8Length = wire_s.length by
    rw [DY.Concat.length_concat, hmac_len]; omega, DY.Concat.split_concat]
  dsimp only [wire_s, trHonestWireMsg]
  simp only [Bind.bind, Pure.pure, Option.bind_some, DY.TrWire.trWireMsgFields?_trWireMsg]; rfl

/-- Step 4: `.messageEncrypt me stateIdx coinsLen pqIdx`. -/
theorem sim_messageEncrypt {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {me : Participant} {stateIdx coinsLen pqIdx : Nat}
    (hr : TraceRel cfg trN tr0) (hpre : (Step.messageEncrypt me stateIdx coinsLen pqIdx).PreCond trN)
    (hloc : (Step.messageEncrypt me stateIdx coinsLen pqIdx).LocalOk trN)
    (hok : (Step.messageEncrypt me stateIdx coinsLen pqIdx).ok trN = true)
    (hd_next : TraceDepthLe cfg.M ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN)) :
    (projStep cfg (.messageEncrypt me stateIdx coinsLen pqIdx)).PreCond tr0 ∧
    (projStep cfg (.messageEncrypt me stateIdx coinsLen pqIdx)).LocalOk tr0 ∧
    (projStep cfg (.messageEncrypt me stateIdx coinsLen pqIdx)).ok tr0 = true ∧
    TraceRel cfg ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN)
      ((projStep cfg (.messageEncrypt me stateIdx coinsLen pqIdx)).next tr0) ∧
    (∃ wire mac msg,
      lastSent trN ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN) = some (DY.Concat.concat wire mac) ∧
      parseTrSignalMsg (DY.Concat.concat wire mac) = some msg ∧
      parseTrSignalMsg (projTerm cfg (DY.Concat.concat wire mac)) = some (projTRSignalMsg cfg msg) ∧
      msg.wire = wire ∧ SafeTerm cfg wire ∧ termDepth wire ≤ cfg.M) := by
  obtain ⟨retIdx, hrun⟩ := stepIn_ok_exists DY.Libsignal.TripleRatchet.messageEncrypt.reachability hok
  have hnextN_eq : (Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN = ((messageEncrypt me stateIdx coinsLen pqIdx).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) trN
  have hnext0_eq : (projStep cfg (.messageEncrypt me stateIdx coinsLen pqIdx)).next tr0 = ((messageEncrypt me stateIdx coinsLen pqIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx) tr0
  dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability] at hrun; unfold messageEncrypt at hrun
  unroll_step hrun st h1 h2 htr1 run_getLocalState_some hst_at
  unroll_unit h2 h3 h4 htr2 run_guard_some hns
  unroll_rand h4 m h6 htr3 32 trN
  unroll_rand h6 coins h8 htr4 coinsLen (trN.append (RndE 32))
  set trN2 := (trN.append (RndE 32)).append (RndE coinsLen)
  set spqrOut := DY.Spqr.spqrSend st.spqr (randTerm (trN.append (RndE 32)).length coinsLen)
  rw [show spqrOut = (spqrOut.1, spqrOut.2.1, spqrOut.2.2) from rfl] at h8 htr4; dsimp only at h8 htr4
  obtain ⟨_, h9, h10, htr5⟩ := run_bind_some h8
  rw [show kdfCk st.cks = ((kdfCk st.cks).1, (kdfCk st.cks).2) from rfl] at h10 htr5; dsimp only at h10 htr5
  rw [(run_sendMessage_eq spqrOut.2.1 trN2).2] at h10 htr5; set trN3 := trN2.append (NetE spqrOut.2.1)
  unroll_step h10 pqSalt h11 h12 htr6 run_receiveMessage_some hpq_net
  set ck' := (kdfCk st.cks).1; set seed := (kdfCk st.cks).2; set keys := trMsgKeys pqSalt seed
  set wire := trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn
    (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm trN.length 32)) spqrOut.2.2
  set mac := computeMac keys.macKey st.myIk st.peerIk wire
  set st' : TRState := { st with cks := ck', ns := st.ns + 1, spqr := spqrOut.1 }
  let evSent : TREvent := .Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm trN.length 32)
  let evMK : TREvent := .MessageKey (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx
  set trN4 := trN3.append (TREvE evSent); set trN5 := trN4.append (TREvE evMK)
  set trN6 := trN5.append (TRStE me st'); set trN7 := trN6.append (NetE (DY.Concat.concat wire mac))
  have htrN_end : ((messageEncrypt me stateIdx coinsLen pqIdx).run trN).2.val = trN7 := by
    have hmk_st : ((logMessageKeyAndStore me (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx st').run trN4).1 = some trN5.length ∧
        ((logMessageKeyAndStore me (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx st').run trN4).2.val = trN6 := by
      unfold logMessageKeyAndStore; exact run_bind_pair (run_logEvent_eq evMK trN4) (run_storeLocalState_eq me st' trN5)
    unfold messageEncrypt; rw [htr1, htr2, htr3, htr4, htr5, htr6]
    exact (run_bind_pair (run_logEvent_eq evSent trN3) <|
      run_bind_pair hmk_st (run_sendMessage_eq (DY.Concat.concat wire mac) trN6)).2
  have hr1 := traceRel_append_rnd hr 32; have hr2 := traceRel_append_rnd hr1 coinsLen
  set tr02 := (tr0.append (RndE 32)).append (RndE coinsLen)
  have hst2 : TRStateSafe cfg trN2 tr02 st := trStateSafe_mono cfg (by trace_le_append) (by trace_le_append) (hr.trSt_safe stateIdx ⟨me, st⟩ hst_at)
  have hm_safe : TermSafe cfg trN2 tr02 (randTerm trN.length 32) := termSafe_randTerm_ge cfg _ _ hr.base_le
  have hcoins_safe : TermSafe cfg trN2 tr02 (randTerm (trN.append (RndE 32)).length coinsLen) :=
    termSafe_randTerm_ge cfg _ _ (by simp; have := hr.base_le; omega)
  have hspqr_safe := termSafe_spqrSend cfg hst2.2.2.2.2.2.2.1 hcoins_safe
  have hd_trN7 : TraceDepthLe cfg.M trN7 := by rwa [hnextN_eq, htrN_end] at hd_next
  have hd_wm := net_append_depth (DY.Trace.le_refl _) hd_trN7
  have hr3 := traceRel_append_net hr2 hspqr_safe.2.1 (net_append_depth (tr₁ := trN2) (by trace_le_append) hd_trN7)
  set tr03 := tr02.append (NetE (projTerm cfg spqrOut.2.1))
  have hst3 : TRStateSafe cfg trN3 tr03 st := trStateSafe_mono cfg (by trace_le_append) (by trace_le_append) hst2
  have hpq3 := termSafe_of_msg hr3 hpq_net; have hkc3 := termSafe_kdfCk cfg hst3.2.2.2.2.1
  have hdhpk3 : TermSafe cfg trN3 tr03 (DY.DiffieHellman.dhPk st.dhs) :=
    termSafe_dhPk cfg hst3.2.2.2.1.1 hst3.2.2.2.1.2.2.1
  have hr4 := traceRel_append_trEv hr3 (ev := evSent) ⟨hdhpk3, ts_mono cfg hm_safe⟩
  set tr04 := tr03.append (TREvE (projTREvent cfg evSent))
  have hr5 := traceRel_append_trEv hr4 (ev := evMK) ⟨ts_mono cfg hst3.2.2.2.2.2.1, ts_mono cfg hkc3.2, ts_mono cfg hpq3⟩
  set tr05 := tr04.append (TREvE (projTREvent cfg evMK))
  have hst5 : TRStateSafe cfg trN5 tr05 st := trStateSafe_mono cfg (by trace_le_append) (by trace_le_append) hst3
  have hr6 := traceRel_append_trSt hr5 me (st := st')
    ⟨hst5.1, hst5.2.1, hst5.2.2.1, hst5.2.2.2.1, ts_mono cfg hkc3.1, hst5.2.2.2.2.2.1, ts_mono cfg hspqr_safe.1, hst5.2.2.2.2.2.2.2⟩
  set tr06 := tr05.append (TRStE me (projTRState cfg st'))
  have hkeys6 := termSafe_trMsgKeys cfg
    (termSafe_mono cfg (trN' := trN6) (tr0' := tr06) (by trace_le_append) (by trace_le_append) hpq3)
    (termSafe_mono cfg (trN' := trN6) (tr0' := tr06) (by trace_le_append) (by trace_le_append) hkc3.2)
  have hm6 : TermSafe cfg trN6 tr06 (randTerm trN.length 32) := ts_mono cfg hm_safe
  have hsym6 : TermSafe cfg trN6 tr06 (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm trN.length 32)) :=
    ⟨(safeTerm_sym cfg _ _ _).mpr ⟨hkeys6.1.1, hkeys6.2.2.1, hm6.1⟩, (noIkB_sym _ _ _).mpr hm6.2.1,
     (fillAllowed_sym cfg _ _ _ _).mpr ⟨hkeys6.1.2.2.1, hkeys6.2.2.2.2.1, hm6.2.2.1⟩, (encapKnown_sym cfg _ _ _ _).mpr hm6.2.2.2⟩
  have hwire6 : TermSafe cfg trN6 tr06 wire :=
    ⟨(safeTerm_trWire cfg _).mpr ⟨(ts_mono cfg hdhpk3).1, hsym6.1, (ts_mono cfg hspqr_safe.2.2).1⟩,
     (noIkB_trWire _).mpr ⟨(ts_mono cfg hdhpk3).2.1, hsym6.2.1, (ts_mono cfg hspqr_safe.2.2).2.1⟩,
     (fillAllowed_trWire cfg _ _).mpr ⟨(ts_mono cfg hdhpk3).2.2.1, hsym6.2.2.1, (ts_mono cfg hspqr_safe.2.2).2.2.1⟩,
     (encapKnown_trWire cfg _ _).mpr ⟨(ts_mono cfg hdhpk3).2.2.2, hsym6.2.2.2, (ts_mono cfg hspqr_safe.2.2).2.2.2⟩⟩
  have hst6 : TRStateSafe cfg trN6 tr06 st := trStateSafe_mono cfg (by trace_le_append) (by trace_le_append) hst3
  have hr7 := traceRel_append_net hr6 (termSafe_concat cfg hwire6 (termSafe_computeMac cfg hkeys6.2.1 hst6.1 hst6.2.1 hwire6)) hd_wm
  have hdhpk_proj := projTerm_id_dhPk cfg (safeTerm_ne_baseA cfg hst2.2.2.2.1.1)
  have hspqr_proj := projTerm_spqrSend cfg st.spqr (randTerm (trN.append (RndE 32)).length coinsLen)
  rw [projTerm_randTerm] at hspqr_proj
  have hmk_proj := projTerm_trMsgKeys cfg pqSalt seed
  have hwire_proj : projTerm cfg wire =
      trHonestWireMsg (DY.DiffieHellman.dhPk (projTRState cfg st).dhs) st.ns st.pn
        (DY.SymEnc.symEnc (trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed)).cipherKey
          (trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed)).iv (randTerm trN.length 32)) (projTerm cfg spqrOut.2.2) := by
    unfold wire; rw [projTerm_trHonestWireMsg, hdhpk_proj, projTerm_sym, projTerm_randTerm, ← hmk_proj]; rfl
  have hmac_proj : projTerm cfg mac =
      computeMac (trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed)).macKey (projTRState cfg st).myIk (projTRState cfg st).peerIk (projTerm cfg wire) := by
    unfold mac; rw [projTerm_computeMac, ← hmk_proj]; rfl
  have h0_run : ((messageEncrypt me stateIdx coinsLen pqIdx).run tr0).1 = some tr06.length ∧
      ((messageEncrypt me stateIdx coinsLen pqIdx).run tr0).2.val = tr06.append (NetE (projTerm cfg (DY.Concat.concat wire mac))) := by
    have hmk_st0 : ((logMessageKeyAndStore me ((projTRState cfg st).sessionInfo me) .sender (projTerm cfg seed)
        (projTerm cfg pqSalt) (projTRState cfg st).ns (projTRState cfg st).rIdx stateIdx (projTRState cfg st')).run tr04).1 = some tr05.length ∧
        ((logMessageKeyAndStore me ((projTRState cfg st).sessionInfo me) .sender (projTerm cfg seed)
        (projTerm cfg pqSalt) (projTRState cfg st).ns (projTRState cfg st).rIdx stateIdx (projTRState cfg st')).run tr04).2.val = tr06 := by
      unfold logMessageKeyAndStore; exact run_bind_pair (run_logEvent_eq (projTREvent cfg evMK) tr04) (run_storeLocalState_eq me (projTRState cfg st') tr05)
    unfold messageEncrypt
    have htr04_eq : tr03.append (TREvE (TREvent.Sent me (projTRState cfg st).peer
        (DY.DiffieHellman.dhPk (projTRState cfg st).dhs) (projTRState cfg st).ns (randTerm trN.length 32))) = tr04 := by
      dsimp only [tr04, evSent, projTREvent, projTRState, projDRState]; rw [hdhpk_proj, projTerm_randTerm]
    refine run_bind_pair (run_getLocalState_of (traceRel_getLocalState_tr hr hst_at)) <|
      run_bind_pair (run_guard_of hns tr0) <| run_bind_pair (run_genRand_rel hr 32) <| run_bind_pair (run_genRand_rel hr1 coinsLen) ?_
    dsimp only; rw [show DY.Spqr.spqrSend (projTRState cfg st).spqr _ = _ from hspqr_proj.symm]; dsimp only
    refine run_bind_pair (run_sendMessage_eq (projTerm cfg spqrOut.2.1) tr02) <|
      run_bind_pair (run_receiveMessage_of (hr3.net_proj pqIdx pqSalt hpq_net)) ?_
    rw [show kdfCk (projTRState cfg st).cks = (projTerm cfg ck', projTerm cfg seed) from (projTerm_kdfCk cfg st.cks).symm]; dsimp only
    refine run_bind_pair (htr04_eq ▸ run_logEvent_eq _ tr03) <| run_bind_pair hmk_st0 ?_
    change ((DY.Network.sendMessage (DY.Concat.concat _ _)).run tr06).1 = _ ∧ _
    dsimp only [projTRState, projDRState] at hwire_proj hmac_proj ⊢
    rw [← hwire_proj, ← hmac_proj, ← projTerm_concat]; exact run_sendMessage_eq _ tr06
  refine ⟨by dsimp only [Step.PreCond, Step.toInput, projStep] at hpre ⊢
             rw [stepIn_preCond_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, coinsLen, pqIdx)] at hpre ⊢
             dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability] at hpre ⊢
             rw [traceRel_isCurrentSnapshot hr stateIdx]; exact hpre,
    by dsimp only [Step.LocalOk, projStep] at hloc ⊢
       unfold encryptOwnSpqrKeyIdx encryptAbortAfterSpqrIdx at hloc ⊢; rw [hr.len_eq]; exact hloc,
    stepIn_ok_of_some DY.Libsignal.TripleRatchet.messageEncrypt.reachability h0_run.1,
    by rw [hnextN_eq, hnext0_eq, htrN_end, h0_run.2]; exact hr7, ?_⟩
  have hparse := parseTrSignalMsg_trHonestWireMsg_computeMac (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn
    (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm trN.length 32)) spqrOut.2.2 keys.macKey st.myIk st.peerIk
  have hlast : lastSent trN ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next trN) = some (DY.Concat.concat wire mac) := by
    rw [hnextN_eq, htrN_end]; unfold lastSent
    have hlt : trN.length < trN7.length := by simp only [trN7, trN6, trN5, trN4, trN3, trN2, append_length]; omega
    simp only [hlt, ↓reduceIte, show trN7.length - 1 = trN6.length by simp only [trN7, append_length]; omega,
      DY.Trace.getMessageSentAt_eq_1, trN7, Symbolic.Swarm.COMPOSED.CompPresPQXDH.at?_append_eq]
  exact ⟨wire, mac, _, hlast, hparse, projTerm_parseTrSignalMsg_of_trunc8_kdf cfg hparse ⟨_, _, rfl⟩,
    rfl, hwire6.1, by rw [termDepth_concat] at hd_wm; omega⟩

/-- Step 5: `.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx`. -/
theorem sim_messageDecrypt {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0)
    (hpre : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).PreCond trN)
    (hok : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).ok trN = true)
    (hd_next : TraceDepthLe cfg.M ((Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next trN)) :
    (projStep cfg (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)).PreCond tr0 ∧
    (projStep cfg (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)).LocalOk tr0 ∧
    (projStep cfg (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)).ok tr0 = true ∧
    TraceRel cfg ((Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next trN)
      ((projStep cfg (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)).next tr0) ∧
    (trN.getMessageSentAt msgIdx).isSome = true ∧
    (∃ rawMsg msg, trN.getMessageSentAt msgIdx = some rawMsg ∧
      parseTrSignalMsg rawMsg = some msg ∧
      parseTrSignalMsg (projTerm cfg rawMsg) = some (projTRSignalMsg cfg msg) ∧
      ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)) := by
  obtain ⟨retIdx, hrun⟩ := stepIn_ok_exists DY.Libsignal.TripleRatchet.messageDecrypt.reachability hok
  have hnextN_eq : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next trN =
      ((messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) trN
  have hnext0_eq : (projStep cfg (.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)).next tr0 =
      ((messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx) tr0
  have hd_trN : TraceDepthLe cfg.M trN := traceDepthLe_of_le (by rw [hnextN_eq]; exact run_le _ trN) hd_next
  dsimp only [DY.Libsignal.TripleRatchet.messageDecrypt.reachability] at hrun; unfold messageDecrypt at hrun
  unroll_step hrun st h1 h2 htr1 run_getLocalState_some hst_at
  obtain ⟨msg, h3, h4, htr2⟩ := run_bind_some h2
  obtain ⟨⟨rawMsg, hraw_net, hp_msg, hver_msg⟩, hrm_t⟩ := run_receiveSignalMsg_some h3; rw [hrm_t] at h4 htr2
  obtain ⟨pending, hdec1, hdec2, hdec_tr⟩ := run_bind_some h4
  have hmsg_dep := parseTrSignalMsg_termDepth_lt hp_msg; have hraw_dep := hd_trN.1 msgIdx rawMsg hraw_net
  have ⟨hdec0_1, hr_dec, hpend_safe, hmac_trunc⟩ :=
    sim_decryptInMemory hM hr (hr.trSt_safe stateIdx ⟨me, st⟩ hst_at)
      (fun c hc => ((trState_field_depths (hd_trN.2.1 stateIdx ⟨me, st⟩ hst_at)).2.2.2.2.2.2.2 c hc).1)
      (termSafe_parseTrSignalMsg cfg hp_msg (termSafe_of_msg hr hraw_net)) (by omega) hdec1
      (traceDepthLe_of_le (by rw [hnextN_eq]; unfold messageDecrypt; rw [htr1, htr2, hdec_tr]; exact run_le _ _) hd_next)
  have ⟨hrat1, hrat2, hr_rat⟩ := sim_pendingLogRatchet hr_dec me hpend_safe
  obtain ⟨cIdx, hc1, hc2, hr_fin⟩ := sim_pendingCommit hM hr_rat me (some stateIdx)
    (pendingDecryptSafe_mono cfg (run_le _ _) (run_le _ _) hpend_safe)
  have hN_end : ((messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run trN).2.val =
      ((pending.commit me (some stateIdx)).run
        ((pending.logRatchet me).run ((decryptInMemory st msg pqIdx spqrMsgIdx).run trN).2.val).2.val).2.val := by
    unfold messageDecrypt; rw [htr1, htr2, hdec_tr]; exact (run_bind_eq hrat1 rfl hc1 rfl).2
  have h0_full : ((messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr0).1 = some cIdx ∧
      ((messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr0).2.val =
        (((projPendingDecrypt cfg pending).commit me (some stateIdx)).run
          (((projPendingDecrypt cfg pending).logRatchet me).run
            ((decryptInMemory (projTRState cfg st) (projTRSignalMsg cfg msg) pqIdx spqrMsgIdx).run tr0).2.val).2.val).2.val := by
    unfold messageDecrypt
    exact run_bind_pair (run_getLocalState_of (traceRel_getLocalState_tr hr hst_at)) <|
      run_bind_pair (run_receiveSignalMsg_of (hr.net_proj msgIdx rawMsg hraw_net)
        (projTerm_parseTrSignalMsg_of_trunc8_kdf cfg hp_msg hmac_trunc) hver_msg) <|
      run_bind_pair ⟨hdec0_1, rfl⟩ <| run_bind_pair ⟨hrat2, rfl⟩ ⟨hc2, rfl⟩
  refine ⟨by dsimp only [Step.PreCond, Step.toInput, projStep] at hpre ⊢
             rw [stepIn_preCond_eq DY.Libsignal.TripleRatchet.messageDecrypt.reachability (me, stateIdx, msgIdx, pqIdx, spqrMsgIdx)] at hpre ⊢
             dsimp only [DY.Libsignal.TripleRatchet.messageDecrypt.reachability] at hpre ⊢
             rw [traceRel_isCurrentSnapshot hr stateIdx]; exact hpre,
    trivial, stepIn_ok_of_some DY.Libsignal.TripleRatchet.messageDecrypt.reachability h0_full.1,
    by rw [hnextN_eq, hnext0_eq, hN_end, h0_full.2]; exact hr_fin, by simp [hraw_net],
    ⟨rawMsg, msg, hraw_net, hp_msg, projTerm_parseTrSignalMsg_of_trunc8_kdf cfg hp_msg hmac_trunc, hmac_trunc⟩⟩

/-- Step 6: `.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx`. -/
theorem sim_messageDecryptSkipped {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {me : Participant} {stateIdx msgIdx skIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hr : TraceRel cfg trN tr0)
    (hpre : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).PreCond trN)
    (hok : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).ok trN = true)
    (hd_next : TraceDepthLe cfg.M ((Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next trN)) :
    (projStep cfg (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx)).PreCond tr0 ∧
    (projStep cfg (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx)).LocalOk tr0 ∧
    (projStep cfg (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx)).ok tr0 = true ∧
    TraceRel cfg ((Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next trN)
      ((projStep cfg (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx)).next tr0) ∧
    (trN.getMessageSentAt msgIdx).isSome = true ∧
    (∃ rawMsg msg, trN.getMessageSentAt msgIdx = some rawMsg ∧
      parseTrSignalMsg rawMsg = some msg ∧
      parseTrSignalMsg (projTerm cfg rawMsg) = some (projTRSignalMsg cfg msg) ∧
      ∃ a b, msg.mac = DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract a b)) := by
  obtain ⟨retIdx, hrun⟩ := stepIn_ok_exists DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability hok
  have hnextN_eq : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next trN =
      ((messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) trN
  have hnext0_eq : (projStep cfg (.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx)).next tr0 =
      ((messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx) tr0
  dsimp only [DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability] at hrun; unfold messageDecryptSkipped at hrun
  unroll_step hrun st h1 h2 htr1 run_getLocalState_some hst_at
  obtain ⟨msg, h3, h4, htr2⟩ := run_bind_some h2
  obtain ⟨⟨rawMsg, hraw_net, hp_msg, hver_msg⟩, hrm_t⟩ := run_receiveSignalMsg_some h3; rw [hrm_t] at h4 htr2
  unroll_step h4 e h5 h6 htr3 run_getEntry_trEv_some hev_at
  cases hev : e.ev with
  | SkippedKeyStored s pk n seed rIdx srcIdx =>
    rw [hev] at h6 htr3 hev_at
    unroll_unit h6 h7 h8 htr4 run_guard_some hgrd; rcases hgrd with ⟨hs_eq, hpk_eq, hn_eq, hfind⟩
    unroll_unit h8 h9 h10 htr5 run_guardTrace_some hnotused
    cases hspqr : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with
    | none => rw [hspqr, DY.Traceful.run_failure] at h10; cases h10
    | some sk =>
      rcases sk with ⟨spqr', key⟩; rw [hspqr] at h10 htr5; dsimp only at h10 htr5
      obtain ⟨_, h11, h12, htr6⟩ := run_bind_some h10
      rw [(run_sendMessage_eq key trN).2] at h12 htr6; set trN1 := trN.append (NetE key)
      unroll_step h12 pqSalt h13 h14 htr7 run_receiveMessage_some hpq_net
      obtain ⟨m, h15, h16, htr8⟩ := run_bind_some h14
      have hst_safe := hr.trSt_safe stateIdx ⟨me, st⟩ hst_at
      have hmsg_safe := termSafe_parseTrSignalMsg cfg hp_msg (termSafe_of_msg hr hraw_net)
      have hev_safe := hr.trEv_safe skIdx _ hev_at; simp only [TREventSafe] at hev_safe
      have hspqr_safe := termSafe_spqrRecv cfg hst_safe.2.2.2.2.2.2.1 hmsg_safe.2.2.2.2 hspqr
      let evSKU : TREvent := .SkippedKeyUsed s skIdx
      let evR : TREvent := .Received me st.peer pk n m
      let evMK : TREvent := .MessageKey s .receiver seed pqSalt n rIdx stateIdx
      set trN2 := trN1.append (TREvE evSKU); set trN3 := trN2.append (TREvE evR)
      set trN4 := trN3.append (TREvE evMK); set trN5 := trN4.append (TRStE me { st with spqr := spqr' })
      have htrN_end : ((messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run trN).2.val = trN5 := by
        unfold messageDecryptSkipped; rw [htr1, htr2, htr3, htr4, hspqr]; dsimp only; rw [htr5, htr6, htr7, htr8]
        rw [(sim_verifyMacAndDecrypt (tr0 := tr0) (termSafe_mono cfg (DY.Trace.append_le _ _) (DY.Trace.le_refl _) hmsg_safe.2.2.2.1) h15).2.1]
        exact (run_bind_pair (run_logEvent_eq evSKU trN1) <| run_bind_pair (run_logEvent_eq evR trN2) <|
          run_bind_pair (run_logEvent_eq evMK trN3) (run_storeLocalState_eq me { st with spqr := spqr' } trN4)).2
      have hd_trN5 : TraceDepthLe cfg.M trN5 := by rwa [hnextN_eq, htrN_end] at hd_next
      have hr1 := traceRel_append_net hr hspqr_safe.2 (net_append_depth (tr₁ := trN) (by trace_le_append) hd_trN5)
      set tr01 := tr0.append (NetE (projTerm cfg key)); set tr02 := tr01.append (TREvE (projTREvent cfg evSKU))
      set tr03 := tr02.append (TREvE (projTREvent cfg evR)); set tr04 := tr03.append (TREvE (projTREvent cfg evMK))
      have hpq1 := termSafe_of_msg hr1 hpq_net
      have ⟨hv1, _, hv20, hm_safe1, hmac_trunc⟩ := sim_verifyMacAndDecrypt (tr0 := tr01) (ts_mono cfg hmsg_safe.2.2.2.1) h15
      have hr2 := traceRel_append_trEv hr1 (ev := evSKU) (ts_mono cfg hev_safe.1)
      have hr3 := traceRel_append_trEv hr2 (ev := evR) ⟨ts_mono cfg hev_safe.2.1, ts_mono cfg hm_safe1⟩
      have hr4 := traceRel_append_trEv hr3 (ev := evMK) ⟨ts_mono cfg hev_safe.1, ts_mono cfg hev_safe.2.2, ts_mono cfg hpq1⟩
      have hst4 : TRStateSafe cfg trN4 tr04 st := trStateSafe_mono cfg (by trace_le_append) (by trace_le_append) hst_safe
      have hr5 := traceRel_append_trSt hr4 me (st := { st with spqr := spqr' })
        ⟨hst4.1, hst4.2.1, hst4.2.2.1, hst4.2.2.2.1, hst4.2.2.2.2.1, hst4.2.2.2.2.2.1, ts_mono cfg hspqr_safe.1, hst4.2.2.2.2.2.2.2⟩
      have hfind0 : (findRecvChain (projTRState cfg st).toDRState.recv (projTerm cfg pk)).isSome = true := by
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hfind
        exact List.find?_isSome.mpr ⟨projRecvChain cfg c, List.mem_map.mpr ⟨c, List.mem_of_find?_eq_some hc, rfl⟩,
          by simp [projRecvChain, beq_iff_eq.mp (List.find?_some (p := fun x : RecvChain => x.ratchetKey == pk) hc)]⟩
      have hguard0 : projSessionInfo cfg s = (projTRState cfg st).sessionInfo me ∧
          projTerm cfg pk = (projTRSignalMsg cfg msg).ratchetKey ∧ n = (projTRSignalMsg cfg msg).counter ∧
          (findRecvChain (projTRState cfg st).toDRState.recv (projTerm cfg pk)).isSome = true :=
        ⟨by rw [hs_eq]; rfl, by rw [hpk_eq]; rfl, hn_eq, hfind0⟩
      have h0_full :
          ((messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr0).1 = some tr04.length ∧
          ((messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run tr0).2.val =
            tr04.append (TRStE me (projTRState cfg { st with spqr := spqr' })) := by
        unfold messageDecryptSkipped
        refine run_bind_pair (run_getLocalState_of (traceRel_getLocalState_tr hr hst_at)) <|
          run_bind_pair (run_receiveSignalMsg_of (hr.net_proj msgIdx rawMsg hraw_net)
            (projTerm_parseTrSignalMsg_of_trunc8_kdf cfg hp_msg hmac_trunc) hver_msg) <|
          run_bind_pair (run_getEntry_trEv_of hr hev_at) ?_
        dsimp only [projTREvent]
        refine run_bind_pair (run_guard_of hguard0 tr0) <|
          run_bind_pair (run_guardTrace_of (p := fun tr => !skippedKeyUsedB tr skIdx) (by rw [traceRel_skippedKeyUsedB hr skIdx]; exact hnotused)) ?_
        rw [show DY.Spqr.spqrRecv (projTRState cfg st).spqr (projTRSignalMsg cfg msg).pqRatchet spqrMsgIdx =
          some (projTerm cfg spqr', projTerm cfg key) by dsimp only [projTRState, projTRSignalMsg]; rw [← projTerm_spqrRecv, hspqr]; rfl]
        dsimp only
        exact run_bind_pair (run_sendMessage_eq (projTerm cfg key) tr0) <|
          run_bind_pair (run_receiveMessage_of (hr1.net_proj pqIdx pqSalt hpq_net)) <|
          run_bind_pair ⟨hv1, hv20⟩ <| run_bind_pair (run_logEvent_eq (projTREvent cfg evSKU) tr01) <|
          run_bind_pair (run_logEvent_eq (projTREvent cfg evR) tr02) <|
          run_bind_pair (run_logEvent_eq (projTREvent cfg evMK) tr03)
            (run_storeLocalState_eq me (projTRState cfg { st with spqr := spqr' }) tr04)
      refine ⟨by dsimp only [Step.PreCond, Step.toInput, projStep] at hpre ⊢
                 rw [stepIn_preCond_eq DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability (me, stateIdx, msgIdx, skIdx, pqIdx, spqrMsgIdx)] at hpre ⊢
                 dsimp only [DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability] at hpre ⊢
                 rw [traceRel_isCurrentSnapshot hr stateIdx]; exact hpre,
        trivial, stepIn_ok_of_some DY.Libsignal.TripleRatchet.messageDecryptSkipped.reachability h0_full.1,
        by rw [hnextN_eq, hnext0_eq, htrN_end, h0_full.2]; exact hr5, by simp [hraw_net],
        ⟨rawMsg, msg, hraw_net, hp_msg, projTerm_parseTrSignalMsg_of_trunc8_kdf cfg hp_msg hmac_trunc, hmac_trunc⟩⟩
  | _ => rw [hev, DY.Traceful.run_failure] at h6; cases h6

/-- Step 7: `.exposeKey me stateIdx k`. -/
theorem sim_exposeKey {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {me : Participant} {stateIdx : Nat} {k : KeyComponent}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0)
    (hloc : (Step.exposeKey me stateIdx k).LocalOk trN)
    (hok : (Step.exposeKey me stateIdx k).ok trN = true)
    (hd_next : TraceDepthLe cfg.M ((Step.exposeKey me stateIdx k).next trN)) :
    (projStep cfg (.exposeKey me stateIdx k)).PreCond tr0 ∧
    (projStep cfg (.exposeKey me stateIdx k)).LocalOk tr0 ∧
    (projStep cfg (.exposeKey me stateIdx k)).ok tr0 = true ∧
    TraceRel cfg ((Step.exposeKey me stateIdx k).next trN)
      ((projStep cfg (.exposeKey me stateIdx k)).next tr0) := by
  obtain ⟨retIdx, hrun⟩ := stepIn_ok_exists DY.Libsignal.TripleRatchet.exposeKey.reachability hok
  have hnextN_eq : (Step.exposeKey me stateIdx k).next trN = ((exposeKey me stateIdx k).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, stateIdx, k) trN
  have hnext0_eq : (projStep cfg (.exposeKey me stateIdx k)).next tr0 = ((exposeKey me stateIdx (projKeyComponent cfg k)).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeKey.reachability (me, stateIdx, projKeyComponent cfg k) tr0
  have hd_trN : TraceDepthLe cfg.M trN := traceDepthLe_of_le (by rw [hnextN_eq]; exact run_le _ trN) hd_next
  dsimp only [DY.Libsignal.TripleRatchet.exposeKey.reachability] at hrun; unfold exposeKey at hrun
  unroll_step hrun st h1 h2 htr1 run_getLocalState_some hst_at
  have hst_safe := hr.trSt_safe stateIdx ⟨me, st⟩ hst_at
  have hg0 := run_getLocalState_of (traceRel_getLocalState_tr hr hst_at)
  have hloc0 : (projStep cfg (.exposeKey me stateIdx k)).LocalOk tr0 := by
    dsimp only [Step.LocalOk, projStep] at hloc ⊢; rw [traceRel_isCurrentSnapshot hr stateIdx]; exact hloc
  have hfin : ∀ (ev : TREvent) (val : DY.Bytes), TREventSafe cfg trN tr0 ev → TermSafe cfg trN tr0 val →
      ((exposeKey me stateIdx k).run trN).2.val = (trN.append (TREvE ev)).append (NetE val) →
      (((exposeKey me stateIdx (projKeyComponent cfg k)).run tr0).1 = some (tr0.append (TREvE (projTREvent cfg ev))).length ∧
       ((exposeKey me stateIdx (projKeyComponent cfg k)).run tr0).2.val = (tr0.append (TREvE (projTREvent cfg ev))).append (NetE (projTerm cfg val))) →
      (projStep cfg (.exposeKey me stateIdx k)).PreCond tr0 ∧ (projStep cfg (.exposeKey me stateIdx k)).LocalOk tr0 ∧
      (projStep cfg (.exposeKey me stateIdx k)).ok tr0 = true ∧
      TraceRel cfg ((Step.exposeKey me stateIdx k).next trN) ((projStep cfg (.exposeKey me stateIdx k)).next tr0) :=
    fun ev val hev hval hN_end h0f =>
      ⟨stepIn_preCond_of DY.Libsignal.TripleRatchet.exposeKey.reachability trivial, hloc0,
       stepIn_ok_of_some DY.Libsignal.TripleRatchet.exposeKey.reachability h0f.1,
       by rw [hnextN_eq, hnext0_eq, hN_end, h0f.2]
          exact (sim_trEv_send_pair hr ev val hev hval).2.2.2 (by rwa [hnextN_eq, hN_end] at hd_next)⟩
  cases k with
  | rk =>
    have hs := sim_trEv_send_pair hr (.ExposedRK (st.sessionInfo me) st.rk st.rIdx) st.rk ⟨hst_safe.2.2.2.2.2.1, hst_safe.2.2.1⟩ hst_safe.2.2.1
    exact hfin (.ExposedRK (st.sessionInfo me) st.rk st.rIdx) st.rk ⟨hst_safe.2.2.2.2.2.1, hst_safe.2.2.1⟩ hst_safe.2.2.1
      (by unfold exposeKey; rw [htr1]; exact hs.1)
      (by dsimp only [projKeyComponent]; unfold exposeKey; exact run_bind_pair hg0 ⟨hs.2.1, hs.2.2.1⟩)
  | dhs =>
    have hs := sim_trEv_send_pair hr (.ExposedDHs (st.sessionInfo me) st.dhs st.rIdx) st.dhs ⟨hst_safe.2.2.2.2.2.1, hst_safe.2.2.2.1⟩ hst_safe.2.2.2.1
    exact hfin (.ExposedDHs (st.sessionInfo me) st.dhs st.rIdx) st.dhs ⟨hst_safe.2.2.2.2.2.1, hst_safe.2.2.2.1⟩ hst_safe.2.2.2.1
      (by unfold exposeKey; rw [htr1]; exact hs.1)
      (by dsimp only [projKeyComponent]; unfold exposeKey; exact run_bind_pair hg0 ⟨hs.2.1, hs.2.2.1⟩)
  | cks =>
    have hs := sim_trEv_send_pair hr (.ExposedCKs (st.sessionInfo me) st.cks st.ns st.rIdx) st.cks ⟨hst_safe.2.2.2.2.2.1, hst_safe.2.2.2.2.1⟩ hst_safe.2.2.2.2.1
    exact hfin (.ExposedCKs (st.sessionInfo me) st.cks st.ns st.rIdx) st.cks ⟨hst_safe.2.2.2.2.2.1, hst_safe.2.2.2.2.1⟩ hst_safe.2.2.2.2.1
      (by unfold exposeKey; rw [htr1]; exact hs.1)
      (by dsimp only [projKeyComponent]; unfold exposeKey; exact run_bind_pair hg0 ⟨hs.2.1, hs.2.2.1⟩)
  | ckr pk =>
    dsimp only at h2 htr1
    cases hf : findRecvChain st.recv pk with
    | none => rw [hf, DY.Traceful.run_failure] at h2; cases h2
    | some c =>
      rw [hf] at h2 htr1
      have hc_mem := List.mem_of_find?_eq_some hf
      have hpk_eq := beq_iff_eq.mp (List.find?_some (p := fun x : RecvChain => x.ratchetKey == pk) hf)
      have hc_safe := hst_safe.2.2.2.2.2.2.2 c hc_mem
      have hdrecv := fun c' hc' => ((trState_field_depths (hd_trN.2.1 stateIdx ⟨me, st⟩ hst_at)).2.2.2.2.2.2.2 c' hc').1
      have hfind0 : findRecvChain (projTRState cfg st).recv (projTerm cfg pk) = some (projRecvChain cfg c) := by
        change findRecvChain (st.recv.map (projRecvChain cfg)) (projTerm cfg pk) = _
        rw [← projTerm_findRecvChain cfg hM (fun c' hc' => ⟨(hst_safe.2.2.2.2.2.2.2 c' hc').1.1, hdrecv c' hc'⟩)
          ⟨by rw [← hpk_eq]; exact hc_safe.1.1, by rw [← hpk_eq]; exact hdrecv c hc_mem⟩, hf]; rfl
      have hs := sim_trEv_send_pair hr (.ExposedCKr (st.sessionInfo me) c.chainKey c.index c.rIdx) c.chainKey ⟨hst_safe.2.2.2.2.2.1, hc_safe.2⟩ hc_safe.2
      exact hfin (.ExposedCKr (st.sessionInfo me) c.chainKey c.index c.rIdx) c.chainKey ⟨hst_safe.2.2.2.2.2.1, hc_safe.2⟩ hc_safe.2
        (by unfold exposeKey; rw [htr1]; exact hs.1)
        (by dsimp only [projKeyComponent]; unfold exposeKey
            exact run_bind_pair hg0 ⟨by dsimp only; rw [hfind0]; exact hs.2.1, by dsimp only; rw [hfind0]; exact hs.2.2.1⟩)

/-- Step 8: `.exposeSpqr me stateIdx`. -/
theorem sim_exposeSpqr {cfg : ProjCfg} {trN tr0 : ExecTrace}
    {me : Participant} {stateIdx : Nat} (hr : TraceRel cfg trN tr0)
    (hloc : (Step.exposeSpqr me stateIdx).LocalOk trN) (hok : (Step.exposeSpqr me stateIdx).ok trN = true)
    (hd_next : TraceDepthLe cfg.M ((Step.exposeSpqr me stateIdx).next trN)) :
    (projStep cfg (.exposeSpqr me stateIdx)).PreCond tr0 ∧ (projStep cfg (.exposeSpqr me stateIdx)).LocalOk tr0 ∧
    (projStep cfg (.exposeSpqr me stateIdx)).ok tr0 = true ∧
    TraceRel cfg ((Step.exposeSpqr me stateIdx).next trN) ((projStep cfg (.exposeSpqr me stateIdx)).next tr0) := by
  obtain ⟨retIdx, hrun⟩ := stepIn_ok_exists DY.Libsignal.TripleRatchet.exposeSpqr.reachability hok
  have hnextN_eq : (Step.exposeSpqr me stateIdx).next trN = ((exposeSpqr me stateIdx).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, stateIdx) trN
  have hnext0_eq : (projStep cfg (.exposeSpqr me stateIdx)).next tr0 = ((exposeSpqr me stateIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSpqr.reachability (me, stateIdx) tr0
  dsimp only [DY.Libsignal.TripleRatchet.exposeSpqr.reachability] at hrun; unfold exposeSpqr at hrun
  unroll_step hrun st h1 h2 htr1 run_getLocalState_some hst_at
  have hst_safe := hr.trSt_safe stateIdx ⟨me, st⟩ hst_at
  obtain ⟨hN2, h01, h02, hr2⟩ := sim_trEv_send_pair hr (.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx) st.spqr
    ⟨hst_safe.2.2.2.2.2.1, hst_safe.2.2.2.2.2.2.1⟩ hst_safe.2.2.2.2.2.2.1
  have hN_end : ((exposeSpqr me stateIdx).run trN).2.val = (trN.append (TREvE (.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx))).append (NetE st.spqr) := by
    unfold exposeSpqr; rw [htr1]; exact hN2
  have h0f : ((exposeSpqr me stateIdx).run tr0).1 = some (tr0.append (TREvE (projTREvent cfg (.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx)))).length ∧
      ((exposeSpqr me stateIdx).run tr0).2.val =
        (tr0.append (TREvE (projTREvent cfg (.ExposedSpqr (st.sessionInfo me) st.spqr st.rIdx)))).append (NetE (projTerm cfg st.spqr)) := by
    unfold exposeSpqr; exact run_bind_pair (run_getLocalState_of (traceRel_getLocalState_tr hr hst_at)) ⟨h01, h02⟩
  exact ⟨stepIn_preCond_of DY.Libsignal.TripleRatchet.exposeSpqr.reachability trivial,
    by dsimp only [Step.LocalOk, projStep] at hloc ⊢; rw [traceRel_isCurrentSnapshot hr stateIdx]; exact hloc,
    stepIn_ok_of_some DY.Libsignal.TripleRatchet.exposeSpqr.reachability h0f.1,
    by rw [hnextN_eq, hnext0_eq, hN_end, h0f.2]; exact hr2 (by rwa [hnextN_eq, hN_end] at hd_next)⟩

/-- Step 9: `.exposeSkipped skIdx`. -/
theorem sim_exposeSkipped {cfg : ProjCfg} {trN tr0 : ExecTrace} {skIdx : Nat}
    (hM : 1 ≤ cfg.M) (hr : TraceRel cfg trN tr0)
    (hloc : (Step.exposeSkipped skIdx).LocalOk trN) (hok : (Step.exposeSkipped skIdx).ok trN = true)
    (hd_next : TraceDepthLe cfg.M ((Step.exposeSkipped skIdx).next trN)) :
    (projStep cfg (.exposeSkipped skIdx)).PreCond tr0 ∧ (projStep cfg (.exposeSkipped skIdx)).LocalOk tr0 ∧
    (projStep cfg (.exposeSkipped skIdx)).ok tr0 = true ∧
    TraceRel cfg ((Step.exposeSkipped skIdx).next trN) ((projStep cfg (.exposeSkipped skIdx)).next tr0) := by
  obtain ⟨retIdx, hrun⟩ := stepIn_ok_exists DY.Libsignal.TripleRatchet.exposeSkipped.reachability hok
  have hnextN_eq : (Step.exposeSkipped skIdx).next trN = ((exposeSkipped skIdx).run trN).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx trN
  have hnext0_eq : (projStep cfg (.exposeSkipped skIdx)).next tr0 = ((exposeSkipped skIdx).run tr0).2.val :=
    stepIn_next_eq DY.Libsignal.TripleRatchet.exposeSkipped.reachability skIdx tr0
  have hd_trN : TraceDepthLe cfg.M trN := traceDepthLe_of_le (by rw [hnextN_eq]; exact run_le _ trN) hd_next
  dsimp only [DY.Libsignal.TripleRatchet.exposeSkipped.reachability] at hrun; unfold exposeSkipped at hrun
  unroll_step hrun e h1 h2 htr1 run_getEntry_trEv_some hev_at
  cases hev : e.ev with
  | SkippedKeyStored s pk n seed rIdx srcIdx =>
    rw [hev] at h2 htr1 hev_at; unroll_unit h2 h3 h4 htr2 run_guardTrace_some hnotused
    have hev_safe := hr.trEv_safe skIdx _ hev_at; simp only [TREventSafe] at hev_safe
    have hev_dep := hd_trN.2.2.1 skIdx _ hev_at; simp only [StepSim.maxDepthTREvent] at hev_dep
    obtain ⟨hN2, h01, h02, hr2⟩ := sim_trEv_send_pair hr (.ExposedMK s seed n rIdx) seed ⟨hev_safe.1, hev_safe.2.2⟩ hev_safe.2.2
    have hN_end : ((exposeSkipped skIdx).run trN).2.val = (trN.append (TREvE (.ExposedMK s seed n rIdx))).append (NetE seed) := by
      unfold exposeSkipped; rw [htr1, htr2]; exact hN2
    have hnotused0 : (!receiverKeyUsedB tr0 (projSessionInfo cfg s) (projTerm cfg seed) n rIdx) = true := by
      rw [traceRel_receiverKeyUsedB hM hr hd_trN hev_safe.1.1 (Nat.le_trans (Nat.le_max_left _ _) hev_dep)
        hev_safe.2.2.1 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hev_dep)) n rIdx]
      exact hnotused
    have h0f : ((exposeSkipped skIdx).run tr0).1 = some (tr0.append (TREvE (projTREvent cfg (.ExposedMK s seed n rIdx)))).length ∧
        ((exposeSkipped skIdx).run tr0).2.val = (tr0.append (TREvE (projTREvent cfg (.ExposedMK s seed n rIdx)))).append (NetE (projTerm cfg seed)) := by
      unfold exposeSkipped; refine run_bind_pair (run_getEntry_trEv_of hr hev_at) ?_
      dsimp only [projTREvent]
      exact run_bind_pair (run_guardTrace_of (p := fun tr => !receiverKeyUsedB tr (projSessionInfo cfg s) (projTerm cfg seed) n rIdx) hnotused0) ⟨h01, h02⟩
    exact ⟨stepIn_preCond_of DY.Libsignal.TripleRatchet.exposeSkipped.reachability trivial,
      by dsimp only [Step.LocalOk, projStep] at hloc ⊢; exact traceRel_isSkippedChainCurrent hr skIdx hloc,
      stepIn_ok_of_some DY.Libsignal.TripleRatchet.exposeSkipped.reachability h0f.1,
      by rw [hnextN_eq, hnext0_eq, hN_end, h0f.2]; exact hr2 (by rwa [hnextN_eq, hN_end] at hd_next)⟩
  | _ => rw [hev, DY.Traceful.run_failure] at h2; cases h2

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSimRuns
