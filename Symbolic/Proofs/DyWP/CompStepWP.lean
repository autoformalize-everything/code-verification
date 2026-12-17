/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad

/-!
# Composed-Model `Preserves` Combinators (`CompStepWP`)

Reusable parametric `CompTrace.Preserves`, `TraceWP`, and `TraceWPLe` combinators for every
primitive and protocol transition of `DY.Libsignal.Composed`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.DyWP.CompStepWP

open DY
open DY.Libsignal.PQXDH (KeyKind PQXDHState PQXDHEvent BundleHandles BobKeyHandles
  PreKeyMsgHandles getKey registerIdentity registerCorruptIdentity genSignedPrekey genPQPrekey
  genOneTimePrekey compromiseIK compromiseSPK compromisePQSPK compromiseOPK breakDH breakKEM
  invertDH invertKEM)
open DY.Libsignal.TripleRatchet (TRState TREvent SessionInfo KeyDir KeyComponent kdfCk
  dhRatchetStep ensureReceiverChain logSkippedKeys logMessageKeyAndStore messageEncrypt
  messageEncryptAbort messageDecrypt messageDecryptSkipped exposeKey exposeSpqr exposeSkipped
  guardTrace traceLength receiveSignalMsg parseTrSignalMsg TRSignalMsg verifyMacAndDecrypt)
open DY.Libsignal.Composed
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE PQStE TRStE PQEvE TREvE CEvE Preserves
  bind_aliceHandshake_at bind_bobHandshake_at TRStateStoredAt TRStEntry NetEntry
  getLocalState_tr_fst getLocalState_tr_snd receiveMessage_fst receiveMessage_snd
  verifyMacAndDecrypt_trace mkRand)

/-! ## Single-append `Preserves` wrappers -/

section SingleAppend

variable {Inv : ExecTrace → Prop}

theorem preserves_sendMessage (h : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg))) (msg : Bytes) :
    Preserves Inv (Network.sendMessage msg) := fun tr hI => by
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact h tr msg hI

theorem preserves_genRand (h : ∀ tr n, Inv tr → Inv (tr.append (RndE n))) (n : Nat) :
    Preserves Inv (Random.genRand n) := fun tr hI => by
  simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact h tr n hI

theorem preserves_storeLocalState_pq {me : Participant} {st : PQXDHState}
    (h : ∀ tr, Inv tr → Inv (tr.append (PQStE me st))) :
    Preserves Inv (PersistentLocalState.storeLocalState me st) := fun tr hI => by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact h tr hI

theorem preserves_storeLocalState_tr {me : Participant} {st : TRState}
    (h : ∀ tr, Inv tr → Inv (tr.append (TRStE me st))) :
    Preserves Inv (PersistentLocalState.storeLocalState me st) := fun tr hI => by
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact h tr hI

private theorem preserves_logEvent_gen {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {ev : Ev} (h : ∀ tr, Inv tr → Inv (tr.append (⟨ev⟩ : ProtocolEvent.ExecEntryT Ev))) :
    Preserves Inv (ProtocolEvent.logEvent ev) := fun tr hI => by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact h tr hI

theorem preserves_logEvent_pq {ev : PQXDHEvent} (h : ∀ tr, Inv tr → Inv (tr.append (PQEvE ev))) :
    Preserves Inv (ProtocolEvent.logEvent ev) := preserves_logEvent_gen h

theorem preserves_logEvent_tr {ev : TREvent} (h : ∀ tr, Inv tr → Inv (tr.append (TREvE ev))) :
    Preserves Inv (ProtocolEvent.logEvent ev) := preserves_logEvent_gen h

theorem preserves_logEvent_c {ev : ComposedEvent} (h : ∀ tr, Inv tr → Inv (tr.append (CEvE ev))) :
    Preserves Inv (ProtocolEvent.logEvent ev) := preserves_logEvent_gen h

end SingleAppend

/-! ## Subprogram & protocol transition combinators -/

section StepPreserves

variable {Inv : ExecTrace → Prop}

theorem preserves_getKey (p : Participant) (stateIdx : Nat) (kind : KeyKind) :
    Preserves Inv (getKey p stateIdx kind) :=
  Preserves.bind (Preserves.getLocalState_pq p stateIdx) fun _ =>
    Preserves.bind (Preserves.guardP _) fun _ => Preserves.pure _

theorem preserves_logMessageKeyAndStore
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (htrSt : ∀ tr me st, Inv tr → Inv (tr.append (TRStE me st)))
    (me : Participant) (s : SessionInfo) (dir : KeyDir) (seed pqSalt : Bytes)
    (counter : UInt32) (rIdx childStateIdx : Nat) (st : TRState) :
    Preserves Inv (logMessageKeyAndStore me s dir seed pqSalt counter rIdx childStateIdx st) :=
  Preserves.bind (preserves_logEvent_tr (htrEv · _)) fun _ =>
    preserves_storeLocalState_tr (htrSt · me st)

theorem preserves_logSkippedKeys_sk
    (htrEv : ∀ tr s pk n seed rIdx src, Inv tr →
      Inv (tr.append (TREvE (.SkippedKeyStored s pk n seed rIdx src))))
    (s : SessionInfo) (ratchetKey : Bytes) (rIdx sourceStateIdx : Nat) :
    ∀ (count : Nat) (ck : Bytes) (idx : UInt32),
      Preserves Inv (logSkippedKeys s ratchetKey rIdx sourceStateIdx ck idx count)
  | 0, _, _ => Preserves.pure ()
  | count + 1, ck, idx =>
    Preserves.bind (preserves_logEvent_tr (htrEv · _ _ _ _ _ _)) fun _ =>
      preserves_logSkippedKeys_sk htrEv s ratchetKey rIdx sourceStateIdx count (kdfCk ck).1 (idx + 1)

theorem preserves_logSkippedKeys
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (s : SessionInfo) (ratchetKey : Bytes) (rIdx sourceStateIdx : Nat)
    (count : Nat) (ck : Bytes) (idx : UInt32) :
    Preserves Inv (logSkippedKeys s ratchetKey rIdx sourceStateIdx ck idx count) :=
  preserves_logSkippedKeys_sk (fun tr _ _ _ _ _ _ h => htrEv tr _ h) s ratchetKey rIdx sourceStateIdx count ck idx

local macro "unfold_inline" h:ident : tactic =>
  `(tactic| simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false }) only [$h:ident])

theorem preserves_dhRatchetStep (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (st : TRState) (peerRatchetKey : Bytes) : Preserves Inv (dhRatchetStep st peerRatchetKey) := by
  unfold_inline DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard
  exact Preserves.bind (Preserves.guardP _) fun _ =>
    Preserves.bind (preserves_genRand hrnd 32) fun _ => Preserves.pure _

theorem preserves_ensureReceiverChain (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (st : TRState) (peerRatchetKey : Bytes) : Preserves Inv (ensureReceiverChain st peerRatchetKey) := by
  unfold_inline DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor
  split
  · exact Preserves.pure _
  · exact Preserves.bind (preserves_dhRatchetStep hrnd st peerRatchetKey) fun ⟨_, _⟩ => Preserves.pure _
  · exact Preserves.failure

local macro "pstep" : tactic => `(tactic| repeat first
  | exact Preserves.pure _
  | exact Preserves.failure
  | exact preserves_sendMessage (by assumption) _
  | exact preserves_logEvent_pq (fun tr h => by apply_assumption; exact h)
  | exact preserves_storeLocalState_pq (fun tr h => by apply_assumption; exact h)
  | exact preserves_storeLocalState_tr (fun tr h => by apply_assumption; exact h)
  | exact preserves_logMessageKeyAndStore (by assumption) (by assumption) _ _ _ _ _ _ _ _ _
  | refine Preserves.bind (Preserves.requireTracePredicate _) fun _ => ?_
  | refine Preserves.bind (Preserves.getLocalState_pq _ _) fun _ => ?_
  | refine Preserves.bind (Preserves.getLocalState_tr _ _) fun _ => ?_
  | refine Preserves.bind (Preserves.guardP _) fun _ => ?_
  | refine Preserves.bind (Preserves.guardTrace _) fun _ => ?_
  | refine Preserves.bind Preserves.traceLength fun _ => ?_
  | refine Preserves.bind (Preserves.receiveMessage _) fun _ => ?_
  | refine Preserves.bind (Preserves.receiveSignalMsg _) fun _ => ?_
  | refine Preserves.bind (Preserves.monadLiftErr _) fun _ => ?_
  | refine Preserves.bind (Preserves.verifyMacAndDecrypt _ _ _ _) fun _ => ?_
  | refine Preserves.bind (preserves_getKey _ _ _) fun _ => ?_
  | refine Preserves.bind (preserves_sendMessage (by assumption) _) fun _ => ?_
  | refine Preserves.bind (preserves_genRand (by assumption) _) fun _ => ?_
  | refine Preserves.bind (preserves_ensureReceiverChain (by assumption) _ _) fun ⟨_, _, _⟩ => ?_
  | refine Preserves.bind (preserves_logMessageKeyAndStore (by assumption) (by assumption) _ _ _ _ _ _ _ _ _) fun _ => ?_
  | refine Preserves.bind (preserves_logSkippedKeys (by assumption) _ _ _ _ _ _ _) fun _ => ?_
  | refine Preserves.bind (preserves_logEvent_pq (fun tr h => by apply_assumption; exact h)) fun _ => ?_
  | refine Preserves.bind (preserves_storeLocalState_pq (fun tr h => by apply_assumption; exact h)) fun _ => ?_
  | refine Preserves.bind (preserves_logEvent_tr (fun tr h => by apply_assumption; exact h)) fun _ => ?_
  | refine Preserves.bind (preserves_logEvent_c (fun tr h => by apply_assumption; exact h)) fun _ => ?_)

theorem preserves_registerIdentity
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqEv : ∀ tr p ik vk, Inv tr → Inv (tr.append (PQEvE (.IdentityRegistered p ik vk true))))
    (hpqSt : ∀ tr p sk, Inv tr → Inv (tr.append (PQStE p { kind := .identity, sk })))
    (p : Participant) : Preserves Inv (registerIdentity p) := by pstep

theorem preserves_registerCorruptIdentity
    (hpqEv1 : ∀ tr p ik vk, Inv tr → Inv (tr.append (PQEvE (.IdentityRegistered p ik vk false))))
    (hpqEv2 : ∀ tr p ik, Inv tr → Inv (tr.append (PQEvE (.CompromisedIK p ik))))
    (p : Participant) (skIdx : Nat) : Preserves Inv (registerCorruptIdentity p skIdx) := by pstep

theorem preserves_genSignedPrekey
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqEv : ∀ tr b spk, Inv tr → Inv (tr.append (PQEvE (.SignedPrekeyPublished b spk))))
    (hpqSt : ∀ tr b sk, Inv tr → Inv (tr.append (PQStE b { kind := .signedPrekey, sk })))
    (b : Participant) (idStateIdx : Nat) : Preserves Inv (genSignedPrekey b idStateIdx) := by pstep

theorem preserves_genPQPrekey
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqEv : ∀ tr b pqpk, Inv tr → Inv (tr.append (PQEvE (.PQPrekeyPublished b pqpk))))
    (hpqSt : ∀ tr b sk, Inv tr → Inv (tr.append (PQStE b { kind := .pqPrekey, sk })))
    (b : Participant) (idStateIdx : Nat) : Preserves Inv (genPQPrekey b idStateIdx) := by pstep

theorem preserves_genOneTimePrekey
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqEv : ∀ tr b opk, Inv tr → Inv (tr.append (PQEvE (.OneTimePrekeyPublished b opk))))
    (hpqSt : ∀ tr b sk, Inv tr → Inv (tr.append (PQStE b { kind := .oneTimePrekey, sk })))
    (b : Participant) : Preserves Inv (genOneTimePrekey b) := by pstep

private theorem preserves_apply {α : Type} {Inv : ExecTrace → Prop} {m : Traceful α} {tr : ExecTrace}
    (hm : Preserves Inv m) (h : Inv tr) : Inv (m.run tr).2.val := hm tr h

theorem preserves_aliceStart_honest
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqEv : ∀ tr a b ikA ikB spk pqpk opk ek ct keys,
      Inv tr → Inv (tr.append (PQEvE (.AliceDone a b ikA ikB spk pqpk opk ek ct keys))))
    (htrEv : ∀ tr a b pk1 pk2, Inv tr → Inv (tr.append (TREvE (.InitSession a b pk1 pk2))))
    (hcEv : ∀ tr ev, Inv tr → Inv (tr.append (CEvE ev)))
    (htrSt : ∀ tr me st, Inv tr → Inv (tr.append (TRStE me st)))
    (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles) :
    Preserves Inv (aliceStart a b idStateIdx regIdxB bh) := fun tr hI => by
  unfold_inline DY.Libsignal.Composed.aliceStart_eq_inline
  refine bind_aliceHandshake_at a b idStateIdx regIdxB bh tr hI (hrnd tr 32 hI) fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  refine preserves_apply ?_ (hrnd _ 32 (hrnd tr 32 hI)); pstep

theorem preserves_aliceStart
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqEv : ∀ tr a b ikA ikB spk pqpk opk ek ct keys,
      Inv tr → Inv (tr.append (PQEvE (.AliceDone a b ikA ikB spk pqpk opk ek ct keys))))
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (hcEv : ∀ tr ev, Inv tr → Inv (tr.append (CEvE ev)))
    (htrSt : ∀ tr me st, Inv tr → Inv (tr.append (TRStE me st)))
    (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles) :
    Preserves Inv (aliceStart a b idStateIdx regIdxB bh) :=
  preserves_aliceStart_honest hnet hrnd hpqEv (fun t _ _ _ _ => htrEv t _) hcEv htrSt a b idStateIdx regIdxB bh

theorem preserves_bobStart
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqOpk : ∀ tr b opk, Inv tr → Inv (tr.append (PQEvE (.OPKUsed b opk))))
    (hpqBob : ∀ tr b a ikB ikA spk pqpk opk ek ct keys,
      Inv tr → Inv (tr.append (PQEvE (.BobDone b a ikB ikA spk pqpk opk ek ct keys))))
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (hcEv : ∀ tr ev, Inv tr → Inv (tr.append (CEvE ev)))
    (htrSt : ∀ tr me st, Inv tr → Inv (tr.append (TRStE me st)))
    (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    Preserves Inv (bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) := fun tr hI => by
  unfold_inline DY.Libsignal.Composed.bobStart_eq_inline
  refine bind_bobHandshake_at b a kh regIdxA mh.ek mh.ct tr hI fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  refine preserves_apply ?_ hI
  pstep; dsimp only
  split
  · split
    · pstep; split <;> (pstep; split <;> pstep)
    · exact Preserves.failure
  · exact Preserves.failure

theorem preserves_messageEncrypt
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (htrSt : ∀ tr me st, Inv tr → Inv (tr.append (TRStE me st)))
    (me : Participant) (stH coinsLen pqIdx : Nat) :
    Preserves Inv (messageEncrypt me stH coinsLen pqIdx) := by pstep

theorem preserves_messageEncryptAbort (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (me : Participant) (stH : Nat) : Preserves Inv (messageEncryptAbort me stH) := by pstep

theorem preserves_messageDecrypt
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (htrSt : ∀ tr me st, Inv tr → Inv (tr.append (TRStE me st)))
    (me : Participant) (stH msgH pqIdx : Nat) (spqrMsgIdx : UInt32) :
    Preserves Inv (messageDecrypt me stH msgH pqIdx spqrMsgIdx) := by
  unfold_inline DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline
  pstep; dsimp only
  split
  · split
    · pstep; split <;> pstep
    · exact Preserves.failure
  · exact Preserves.failure

theorem preserves_messageDecryptSkipped
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (htrSt : ∀ tr me st, Inv tr → Inv (tr.append (TRStE me st)))
    (me : Participant) (stH msgH evH pqIdx : Nat) (spqrMsgIdx : UInt32) :
    Preserves Inv (messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx) := by
  unfold messageDecryptSkipped
  pstep; refine Preserves.bind (Preserves.getEntry evH) fun ⟨ev⟩ => ?_
  cases ev <;> try exact Preserves.failure
  dsimp only; pstep; split <;> pstep

private theorem preserves_exposeKey_exp
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (htrEv : ∀ tr ev, (∀ s d sd pq n r p, ev ≠ .MessageKey s d sd pq n r p) →
      (∀ s pk n sd r src, ev ≠ .SkippedKeyStored s pk n sd r src) → Inv tr → Inv (tr.append (TREvE ev)))
    (me : Participant) (stH : Nat) (k : KeyComponent) : Preserves Inv (exposeKey me stH k) := by
  unfold exposeKey
  pstep; cases k <;> dsimp only <;> try (split <;> try exact Preserves.failure)
  all_goals
    exact Preserves.bind
      (preserves_logEvent_tr (htrEv · _ (by rintro _ _ _ _ _ _ _ ⟨⟩) (by rintro _ _ _ _ _ _ ⟨⟩)))
      fun _ => preserves_sendMessage hnet _

theorem preserves_exposeKey (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (me : Participant) (stH : Nat) (k : KeyComponent) : Preserves Inv (exposeKey me stH k) :=
  preserves_exposeKey_exp hnet (fun tr ev _ _ => htrEv tr ev) me stH k

theorem preserves_exposeSpqr (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (me : Participant) (stH : Nat) : Preserves Inv (exposeSpqr me stH) := by pstep

private theorem preserves_exposeSkipped_exp
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (htrEv : ∀ tr ev, (∀ s d sd pq n r p, ev ≠ .MessageKey s d sd pq n r p) →
      (∀ s pk n sd r src, ev ≠ .SkippedKeyStored s pk n sd r src) → Inv tr → Inv (tr.append (TREvE ev)))
    (evH : Nat) : Preserves Inv (exposeSkipped evH) := by
  unfold exposeSkipped
  refine Preserves.bind (Preserves.getEntry evH) fun ⟨ev⟩ => ?_
  cases ev <;> try exact Preserves.failure
  pstep; exact Preserves.bind
    (preserves_logEvent_tr (htrEv · _ (by rintro _ _ _ _ _ _ _ ⟨⟩) (by rintro _ _ _ _ _ _ ⟨⟩))) fun _ =>
    preserves_sendMessage hnet _

theorem preserves_exposeSkipped (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (htrEv : ∀ tr ev, Inv tr → Inv (tr.append (TREvE ev)))
    (evH : Nat) : Preserves Inv (exposeSkipped evH) :=
  preserves_exposeSkipped_exp hnet (fun tr ev _ _ => htrEv tr ev) evH

theorem preserves_compromiseIK (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hpqEv : ∀ tr p ik, Inv tr → Inv (tr.append (PQEvE (.CompromisedIK p ik))))
    (p : Participant) (stateIdx : Nat) : Preserves Inv (compromiseIK p stateIdx) := by pstep

theorem preserves_compromiseSPK (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hpqEv : ∀ tr b spk, Inv tr → Inv (tr.append (PQEvE (.CompromisedSPK b spk))))
    (b : Participant) (stateIdx : Nat) : Preserves Inv (compromiseSPK b stateIdx) := by pstep

theorem preserves_compromisePQSPK (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hpqEv : ∀ tr b pqpk, Inv tr → Inv (tr.append (PQEvE (.CompromisedPQSPK b pqpk))))
    (b : Participant) (stateIdx : Nat) : Preserves Inv (compromisePQSPK b stateIdx) := by pstep

theorem preserves_compromiseOPK (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hpqEv : ∀ tr b opk, Inv tr → Inv (tr.append (PQEvE (.CompromisedOPK b opk))))
    (b : Participant) (stateIdx : Nat) : Preserves Inv (compromiseOPK b stateIdx) := by pstep

theorem preserves_breakDH (hpqEv : ∀ tr, Inv tr → Inv (tr.append (PQEvE .BrokenDH))) :
    Preserves Inv breakDH := preserves_logEvent_pq hpqEv

theorem preserves_breakKEM (hpqEv : ∀ tr, Inv tr → Inv (tr.append (PQEvE .BrokenKEM))) :
    Preserves Inv breakKEM := preserves_logEvent_pq hpqEv

theorem preserves_invertDH (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg))) (msgIdx : Nat) :
    Preserves Inv (invertDH msgIdx) := by
  unfold DY.Libsignal.PQXDH.invertDH; pstep; split <;> pstep

theorem preserves_invertKEM (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg))) (msgIdx : Nat) :
    Preserves Inv (invertKEM msgIdx) := by pstep

end StepPreserves

/-! ## Generic `TraceWP` & `TraceWPLe` Hoare-Style Combinators -/

@[expose] def TraceWP (Inv : ExecTrace → Prop) (tr : ExecTrace) {α : Type}
    (Q : ExecTrace → α → Prop) (x : Traceful α) : Prop :=
  Inv tr → Inv (x.run tr).2.val ∧ ∀ a, (x.run tr).1 = some a → Q (x.run tr).2.val a

theorem TraceWP.to_preserves {Inv : ExecTrace → Prop} {α : Type} {Q : ExecTrace → α → Prop}
    {x : Traceful α} (h : ∀ tr, TraceWP Inv tr Q x) : Preserves Inv x :=
  fun tr hI => (h tr hI).1

section TraceWPComb

variable {Inv : ExecTrace → Prop} {tr : ExecTrace}

theorem TraceWP.weaken {α : Type} {Q₁ Q₂ : ExecTrace → α → Prop} {x : Traceful α}
    (hx : TraceWP Inv tr Q₁ x) (hw : ∀ tr' a, Q₁ tr' a → Q₂ tr' a) : TraceWP Inv tr Q₂ x :=
  fun hI => let ⟨h1, h2⟩ := hx hI; ⟨h1, fun a ha => hw _ a (h2 a ha)⟩

theorem TraceWP.of_preserves {α : Type} {x : Traceful α} (hx : Preserves Inv x) :
    TraceWP Inv tr (fun _ _ => True) x := fun hI => ⟨hx tr hI, fun _ _ => trivial⟩

theorem TraceWP.bind {α β : Type} {Q : ExecTrace → α → Prop} {R : ExecTrace → β → Prop}
    {x : Traceful α} {f : α → Traceful β}
    (hx : TraceWP Inv tr Q x) (hf : ∀ tr1 a, tr ≤ tr1 → Q tr1 a → TraceWP Inv tr1 R (f a)) :
    TraceWP Inv tr R (x >>= f) := fun hI => by
  rw [DY.Traceful.run_bind]; have hx0 := hx hI
  rcases h : x.run tr with ⟨_ | a, trMid, hmid⟩ <;> rw [h] at hx0
  · exact ⟨hx0.1, fun _ hb => by cases hb⟩
  · exact hf trMid a hmid (hx0.2 a rfl) hx0.1

private theorem TraceWP.of_id {α : Type} {x : Traceful α} (hx : (x.run tr).2.val = tr) :
    TraceWP Inv tr (fun tr1 _ => tr1 = tr) x := fun hI => by rw [hx]; exact ⟨hI, fun _ _ => rfl⟩

theorem TraceWP.pure {α : Type} {Q : ExecTrace → α → Prop} (a : α) (ha : Q tr a) :
    TraceWP Inv tr Q (Pure.pure a : Traceful α) := fun hI => by
  rw [DY.Traceful.run_pure]; exact ⟨hI, fun _ hb => Option.some.inj hb ▸ ha⟩

theorem TraceWP.failure {α : Type} {Q : ExecTrace → α → Prop} :
    TraceWP Inv tr Q (Alternative.failure : Traceful α) := fun hI => by
  rw [DY.Traceful.run_failure]; exact ⟨hI, fun _ hb => by cases hb⟩

theorem TraceWP.guardP (p : Prop) [Decidable p] :
    TraceWP Inv tr (fun tr1 _ => tr1 = tr ∧ p) (_root_.guard p : Traceful Unit) := by
  unfold _root_.guard; split
  · exact TraceWP.pure () ⟨rfl, ‹_›⟩
  · exact TraceWP.failure

theorem TraceWP.guardTrace (p : ExecTrace → Bool) :
    TraceWP Inv tr (fun tr1 _ => tr1 = tr) (guardTrace p) :=
  TraceWP.of_id (by unfold DY.Libsignal.TripleRatchet.guardTrace; rw [Traceful.run_mk])

theorem TraceWP.traceLength :
    TraceWP Inv tr (fun tr1 n => tr1 = tr ∧ n = tr.length) traceLength := fun hI => by
  unfold DY.Libsignal.TripleRatchet.traceLength; rw [Traceful.run_mk]
  exact ⟨hI, fun _ h => ⟨rfl, (Option.some.inj h).symm⟩⟩

theorem TraceWP.getEntry {E : Type} [ExecTraceTypes.Has E] (i : Nat) :
    TraceWP Inv tr (fun tr1 e => tr1 = tr ∧ (tr.at? i : Option E) = some e) (getEntry i : Traceful E) :=
  fun hI => by simp only [getEntry_eq_1]; rw [Traceful.run_mk]; exact ⟨hI, fun _ ha => ⟨rfl, ha⟩⟩

theorem TraceWP.getLocalState_tr (me : Participant) (stH : Nat) :
    TraceWP Inv tr (fun tr1 st => tr1 = tr ∧ TRStateStoredAt me st stH tr)
      (PersistentLocalState.getLocalState me stH : Traceful TRState) := fun hI => by
  rw [getLocalState_tr_snd]; refine ⟨hI, fun st hst => ?_⟩
  rw [getLocalState_tr_fst] at hst
  rcases he : (tr.at? stH : Option TRStEntry) with _ | ⟨⟨p, st'⟩⟩ <;> rw [he] at hst
  · cases hst
  · dsimp only at hst; by_cases hp : p = me
    · subst hp; simp only [↓reduceIte] at hst; cases hst; exact ⟨rfl, he⟩
    · simp only [hp, ↓reduceIte] at hst; cases hst

theorem TraceWP.receiveMessage (msgH : Nat) :
    TraceWP Inv tr (fun tr1 b => tr1 = tr ∧ b.AttackerKnows tr) (Network.receiveMessage msgH) := fun hI => by
  rw [receiveMessage_snd]; refine ⟨hI, fun a ha => ?_⟩
  rw [receiveMessage_fst] at ha
  rcases hat : (tr.at? msgH : Option NetEntry) with _ | ⟨⟨b⟩⟩ <;> rw [hat] at ha
  · cases ha
  · cases Option.some.inj ha
    exact ⟨rfl, Trace.MessageSentAt_implies_AttackerKnows tr a msgH
      ((Trace.MessageSentAt_eq_1 tr a msgH).mpr hat)⟩

theorem TraceWP.receiveSignalMsg (msgH : Nat) :
    TraceWP Inv tr
      (fun tr1 msg => tr1 = tr ∧ ∃ raw : Bytes, raw.AttackerKnows tr ∧
        parseTrSignalMsg raw = some msg)
      (receiveSignalMsg msgH) := by
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg
  refine TraceWP.bind (TraceWP.receiveMessage msgH) fun tr1 t _ ⟨ht, hraw_ak⟩ => ?_
  subst tr1
  rcases hp : parseTrSignalMsg t with _ | msg
  · exact TraceWP.failure
  · exact TraceWP.bind (TraceWP.guardP _) fun _ _ _ ⟨ht1, _⟩ => TraceWP.pure msg ⟨ht1, t, hraw_ak, hp⟩

theorem TraceWP.verifyMacAndDecrypt (st : TRState) (msg : TRSignalMsg) (pqSalt seed : Bytes) :
    TraceWP Inv tr (fun tr1 _ => tr1 = tr) (verifyMacAndDecrypt st msg pqSalt seed) :=
  TraceWP.of_id (verifyMacAndDecrypt_trace st msg pqSalt seed tr)

theorem TraceWP.genRand (n : Nat) (hrnd : Inv tr → Inv (tr.append (RndE n))) :
    TraceWP Inv tr (fun tr1 r => r = mkRand tr.length n ∧ tr1 = tr.append (RndE n))
      (Random.genRand n) := fun hI => by
  simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
    DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact ⟨hrnd hI, fun _ hb => ⟨(Option.some.inj hb).symm, trivial⟩⟩

theorem TraceWP.sendMessage {m : DY.Bytes} (hnet : Inv tr → Inv (tr.append (NetE m))) :
    TraceWP Inv tr (fun tr1 _ => tr1 = tr.append (NetE m)) (Network.sendMessage m) := fun hI => by
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact ⟨hnet hI, fun _ _ => rfl⟩

theorem TraceWP.logEvent_tr {ev : TREvent} (hev : Inv tr → Inv (tr.append (TREvE ev))) :
    TraceWP Inv tr (fun tr1 _ => tr1 = tr.append (TREvE ev)) (ProtocolEvent.logEvent ev) := fun hI => by
  simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
    DY.Traceful.run_mk, DY.Traceful.run_pure]
  exact ⟨hev hI, fun _ _ => trivial⟩

theorem TraceWP.storeLocalState_tr {p : Participant} {st : TRState}
    (hst : Inv tr → Inv (tr.append (TRStE p st))) :
    TraceWP Inv tr (fun tr1 i => tr1 = tr.append (TRStE p st) ∧ i = tr.length)
      (PersistentLocalState.storeLocalState p st) := fun hI => by
  rw [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, DY.Traceful.run_mk]
  exact ⟨hst hI, fun _ hb => ⟨rfl, (Option.some.inj hb).symm⟩⟩

end TraceWPComb

theorem logSkippedKeys_run_fst_and_len (s : SessionInfo) (pk : Bytes) (rIdx src : Nat) :
    ∀ (ck : Bytes) (idx : UInt32) (k : Nat) (tr : ExecTrace),
      ((logSkippedKeys s pk rIdx src ck idx k).run tr).1 = some () ∧
      ((logSkippedKeys s pk rIdx src ck idx k).run tr).2.val.length = tr.length + k
  | _, _, 0, _ => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys; rw [DY.Traceful.run_pure]; exact ⟨rfl, rfl⟩
  | ck, idx, k + 1, tr => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys
    rw [DY.Traceful.run_bind]
    have hlog : (ProtocolEvent.logEvent
        (TREvent.SkippedKeyStored s pk idx (kdfCk ck).2 rIdx src)).run tr =
        (some (), ⟨tr.append (TREvE (.SkippedKeyStored s pk idx (kdfCk ck).2 rIdx src)),
          DY.Trace.append_le _ _⟩) := by
      simp only [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_bind,
        DY.Traceful.run_mk, DY.Traceful.run_pure]
    rw [hlog]; dsimp only
    obtain ⟨hfst, hlen⟩ := logSkippedKeys_run_fst_and_len s pk rIdx src (kdfCk ck).1 (idx + 1) k _
    exact ⟨hfst, by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hlen; omega⟩

theorem TraceWP.logSkippedKeys {Inv : ExecTrace → Prop}
    (hev : ∀ tr s pk n seed rIdx src, Inv tr →
      Inv (tr.append (TREvE (.SkippedKeyStored s pk n seed rIdx src))))
    (s : SessionInfo) (pk : Bytes) (rIdx src : Nat) :
    ∀ (k : Nat) (ck : Bytes) (n : UInt32) {tr : ExecTrace},
      TraceWP Inv tr (fun _ _ => True) (logSkippedKeys s pk rIdx src ck n k)
  | 0, _, _, _ => TraceWP.pure () trivial
  | k + 1, ck, n, _ =>
    TraceWP.bind (TraceWP.logEvent_tr (hev _ _ _ _ _ _ _)) fun _ _ _ _ =>
      TraceWP.logSkippedKeys hev s pk rIdx src k (kdfCk ck).1 (n + 1)

@[expose] def TraceWPLe (T : ExecTrace) (Inv : ExecTrace → Prop) (tr : ExecTrace) {α : Type}
    (Q : ExecTrace → α → Prop) (x : Traceful α) : Prop :=
  Inv tr → (x.run tr).2.val ≤ T →
    Inv (x.run tr).2.val ∧ ∀ a, (x.run tr).1 = some a → Q (x.run tr).2.val a

section TraceWPLeComb

variable {T : ExecTrace} {Inv : ExecTrace → Prop} {tr : ExecTrace}

theorem TraceWPLe.of_traceWP {α : Type} {Q : ExecTrace → α → Prop} {x : Traceful α}
    (h : TraceWP Inv tr Q x) : TraceWPLe T Inv tr Q x := fun hI _ => h hI

theorem TraceWPLe.weaken {α : Type} {Q R : ExecTrace → α → Prop} {x : Traceful α}
    (h : TraceWPLe T Inv tr Q x) (hQR : ∀ tr1 a, Q tr1 a → R tr1 a) :
    TraceWPLe T Inv tr R x := fun hI hle => let ⟨h1, h2⟩ := h hI hle; ⟨h1, fun a ha => hQR _ a (h2 a ha)⟩

theorem TraceWPLe.bind {α β : Type} {Q : ExecTrace → α → Prop} {R : ExecTrace → β → Prop}
    {x : Traceful α} {f : α → Traceful β} (hx : TraceWPLe T Inv tr Q x)
    (hf : ∀ tr1 a, tr ≤ tr1 → tr1 ≤ T → Q tr1 a → TraceWPLe T Inv tr1 R (f a)) :
    TraceWPLe T Inv tr R (x >>= f) := fun hI hle => by
  rw [DY.Traceful.run_bind] at hle ⊢
  rcases h : x.run tr with ⟨_ | a, trMid, hmid⟩ <;> rw [h] at hle
  · have hx0 := hx hI (by rw [h]; exact hle); rw [h] at hx0; exact ⟨hx0.1, fun _ hb => by cases hb⟩
  · have hmid_le : trMid ≤ T := Trace.le_trans _ _ _ ((f a).run trMid).2.property hle
    have hx0 := hx hI (by rw [h]; exact hmid_le); rw [h] at hx0
    exact hf trMid a hmid hmid_le (hx0.2 a rfl) hx0.1 hle

theorem TraceWPLe.getLocalState_tr (me : Participant) (stH : Nat) :
    TraceWPLe T Inv tr
      (fun tr1 st => tr1 = tr ∧ TRStateStoredAt me st stH tr ∧ TRStateStoredAt me st stH T)
      (PersistentLocalState.getLocalState me stH : Traceful TRState) := fun hI hle => by
  rw [getLocalState_tr_snd] at hle
  have ⟨h1, h2⟩ := TraceWP.getLocalState_tr (Inv := Inv) (tr := tr) me stH hI
  exact ⟨h1, fun st hst => let ⟨htr, hs⟩ := h2 st hst
    ⟨htr, hs, Symbolic.Swarm.COMPOSED.CompTrace.trStateStoredAt_mono hle hs⟩⟩

end TraceWPLeComb

/-! ## One-Shot Composed Reachability Induction -/

theorem reachability_of_steps (Inv : ExecTrace → Prop)
    (hnil : Inv Trace.nil)
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqEv : ∀ tr ev, Inv tr → Inv (tr.append (PQEvE ev)))
    (hpqSt : ∀ tr p st, Inv tr → Inv (tr.append (PQStE p st)))
    (htrEvExp : ∀ tr ev,
      (∀ s d sd pq n r p, ev ≠ .MessageKey s d sd pq n r p) →
      (∀ s pk n sd r src, ev ≠ .SkippedKeyStored s pk n sd r src) →
      Inv tr → Inv (tr.append (TREvE ev)))
    (hAlice : ∀ a b idStateIdx regIdxB bh tr,
      tr.Reachable reachability → Inv tr → Inv ((aliceStart a b idStateIdx regIdxB bh).run tr).2.val)
    (hBob : ∀ b a kh regIdxA mh pqIdx spqrMsgIdx tr,
      tr.Reachable reachability → Inv tr → Inv ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr).2.val)
    (hEnc : ∀ me stH coinsLen pqIdx tr,
      tr.Reachable reachability →
      reachability.PreCond ⟨⟨8, by decide⟩, (me, stH, coinsLen, pqIdx)⟩ tr →
      Inv tr → Inv ((messageEncrypt me stH coinsLen pqIdx).run tr).2.val)
    (hDec : ∀ me stH msgH pqIdx spqrMsgIdx tr,
      tr.Reachable reachability →
      reachability.PreCond ⟨⟨10, by decide⟩, (me, stH, msgH, pqIdx, spqrMsgIdx)⟩ tr →
      Inv tr → Inv ((messageDecrypt me stH msgH pqIdx spqrMsgIdx).run tr).2.val)
    (hDecSk : ∀ me stH msgH evH pqIdx spqrMsgIdx tr,
      tr.Reachable reachability →
      reachability.PreCond ⟨⟨11, by decide⟩, (me, stH, msgH, evH, pqIdx, spqrMsgIdx)⟩ tr →
      Inv tr → Inv ((messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx).run tr).2.val) :
    ∀ {tr : ExecTrace}, tr.Reachable reachability → Inv tr := by
  intro tr hReach; induction hReach with
  | Base => exact hnil
  | Step input hPre hR ih =>
    rcases input with ⟨⟨i, hi⟩, inp⟩
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    · exact preserves_sendMessage hnet inp _ ih
    · exact preserves_registerIdentity hnet hrnd (fun t _ _ _ => hpqEv t _) (fun t p _ => hpqSt t p _) inp _ ih
    · rcases inp with ⟨p, skIdx⟩
      exact preserves_registerCorruptIdentity (fun t _ _ _ => hpqEv t _) (fun t _ _ => hpqEv t _) p skIdx _ ih
    · rcases inp with ⟨b, idH⟩
      exact preserves_genSignedPrekey hnet hrnd (fun t _ _ => hpqEv t _) (fun t b _ => hpqSt t b _) b idH _ ih
    · rcases inp with ⟨b, idH⟩
      exact preserves_genPQPrekey hnet hrnd (fun t _ _ => hpqEv t _) (fun t b _ => hpqSt t b _) b idH _ ih
    · exact preserves_genOneTimePrekey hnet hrnd (fun t _ _ => hpqEv t _) (fun t b _ => hpqSt t b _) inp _ ih
    · rcases inp with ⟨a, b, idH, regB, bh⟩; exact hAlice a b idH regB bh _ hR ih
    · rcases inp with ⟨b, a, kh, regA, mh, pqIdx, spqrIdx⟩; exact hBob b a kh regA mh pqIdx spqrIdx _ hR ih
    · rcases inp with ⟨me, stH, coinsLen, pqIdx⟩; exact hEnc me stH coinsLen pqIdx _ hR hPre ih
    · rcases inp with ⟨me, stH⟩; exact preserves_messageEncryptAbort hrnd me stH _ ih
    · rcases inp with ⟨me, stH, msgH, pqIdx, spqrIdx⟩; exact hDec me stH msgH pqIdx spqrIdx _ hR hPre ih
    · rcases inp with ⟨me, stH, msgH, evH, pqIdx, spqrIdx⟩; exact hDecSk me stH msgH evH pqIdx spqrIdx _ hR hPre ih
    · rcases inp with ⟨me, stH, k⟩; exact preserves_exposeKey_exp hnet htrEvExp me stH k _ ih
    · rcases inp with ⟨me, stH⟩
      exact (Preserves.bind (Preserves.getLocalState_tr me stH) fun _ =>
        Preserves.bind (preserves_logEvent_tr (htrEvExp · _ (by rintro _ _ _ _ _ _ _ ⟨⟩) (by rintro _ _ _ _ _ _ ⟨⟩))) fun _ =>
        preserves_sendMessage hnet _) _ ih
    · exact preserves_exposeSkipped_exp hnet htrEvExp inp _ ih
    · rcases inp with ⟨p, stateIdx⟩; exact preserves_compromiseIK hnet (fun t _ _ => hpqEv t _) p stateIdx _ ih
    · rcases inp with ⟨b, stateIdx⟩; exact preserves_compromiseSPK hnet (fun t _ _ => hpqEv t _) b stateIdx _ ih
    · rcases inp with ⟨b, stateIdx⟩; exact preserves_compromisePQSPK hnet (fun t _ _ => hpqEv t _) b stateIdx _ ih
    · rcases inp with ⟨b, stateIdx⟩; exact preserves_compromiseOPK hnet (fun t _ _ => hpqEv t _) b stateIdx _ ih
    · exact preserves_breakDH (fun t => hpqEv t _) _ ih
    · exact preserves_breakKEM (fun t => hpqEv t _) _ ih
    · exact preserves_invertDH hnet inp _ ih
    · exact preserves_invertKEM hnet inp _ ih
    · omega

theorem reachability_of_steps_le {T : ExecTrace} (Inv : ExecTrace → Prop)
    (hnil : Inv Trace.nil)
    (hnet : ∀ tr msg, Inv tr → Inv (tr.append (NetE msg)))
    (hrnd : ∀ tr n, Inv tr → Inv (tr.append (RndE n)))
    (hpqEv : ∀ tr ev, Inv tr → Inv (tr.append (PQEvE ev)))
    (hpqSt : ∀ tr p st, Inv tr → Inv (tr.append (PQStE p st)))
    (htrEvExp : ∀ tr ev,
      (∀ s d sd pq n r p, ev ≠ .MessageKey s d sd pq n r p) →
      (∀ s pk n sd r src, ev ≠ .SkippedKeyStored s pk n sd r src) →
      Inv tr → Inv (tr.append (TREvE ev)))
    (hAlice : ∀ a b idStateIdx regIdxB bh tr,
      tr.Reachable reachability → tr ≤ T →
      ((aliceStart a b idStateIdx regIdxB bh).run tr).2.val ≤ T →
      Inv tr → Inv ((aliceStart a b idStateIdx regIdxB bh).run tr).2.val)
    (hBob : ∀ b a kh regIdxA mh pqIdx spqrMsgIdx tr,
      tr.Reachable reachability → tr ≤ T →
      ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr).2.val ≤ T →
      Inv tr → Inv ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr).2.val)
    (hEnc : ∀ me stH coinsLen pqIdx tr,
      tr.Reachable reachability → tr ≤ T →
      ((messageEncrypt me stH coinsLen pqIdx).run tr).2.val ≤ T →
      reachability.PreCond ⟨⟨8, by decide⟩, (me, stH, coinsLen, pqIdx)⟩ tr →
      Inv tr → Inv ((messageEncrypt me stH coinsLen pqIdx).run tr).2.val)
    (hDec : ∀ me stH msgH pqIdx spqrMsgIdx tr,
      tr.Reachable reachability → tr ≤ T →
      ((messageDecrypt me stH msgH pqIdx spqrMsgIdx).run tr).2.val ≤ T →
      reachability.PreCond ⟨⟨10, by decide⟩, (me, stH, msgH, pqIdx, spqrMsgIdx)⟩ tr →
      Inv tr → Inv ((messageDecrypt me stH msgH pqIdx spqrMsgIdx).run tr).2.val)
    (hDecSk : ∀ me stH msgH evH pqIdx spqrMsgIdx tr,
      tr.Reachable reachability → tr ≤ T →
      ((messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx).run tr).2.val ≤ T →
      reachability.PreCond ⟨⟨11, by decide⟩, (me, stH, msgH, evH, pqIdx, spqrMsgIdx)⟩ tr →
      Inv tr → Inv ((messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx).run tr).2.val) :
    ∀ {tr : ExecTrace}, tr.Reachable reachability → tr ≤ T → Inv tr :=
  have app : ∀ {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E},
      tr.append e ≤ T → tr ≤ T := fun hle => Trace.le_trans _ _ _ (Trace.append_le _ _) hle
  have run : ∀ {α : Type} {x : Traceful α} {tr : ExecTrace},
      (Traceful.run x tr).2.val ≤ T → tr ≤ T := fun {_ x tr} hle =>
    Trace.le_trans _ _ _ (Traceful.run x tr).2.property hle
  reachability_of_steps (fun tr => tr ≤ T → Inv tr) (fun _ => hnil)
    (fun tr msg ih hle => hnet tr msg (ih (app hle)))
    (fun tr n ih hle => hrnd tr n (ih (app hle)))
    (fun tr ev ih hle => hpqEv tr ev (ih (app hle)))
    (fun tr p st ih hle => hpqSt tr p st (ih (app hle)))
    (fun tr ev h1 h2 ih hle => htrEvExp tr ev h1 h2 (ih (app hle)))
    (fun a b i r bh tr hR ih hle => hAlice a b i r bh tr hR (run hle) hle (ih (run hle)))
    (fun b a kh r mh pq sp tr hR ih hle => hBob b a kh r mh pq sp tr hR (run hle) hle (ih (run hle)))
    (fun me st c pq tr hR hP ih hle => hEnc me st c pq tr hR (run hle) hle hP (ih (run hle)))
    (fun me st m pq sp tr hR hP ih hle => hDec me st m pq sp tr hR (run hle) hle hP (ih (run hle)))
    (fun me st m ev pq sp tr hR hP ih hle => hDecSk me st m ev pq sp tr hR (run hle) hle hP (ih (run hle)))

end Symbolic.Proofs.DyWP.CompStepWP
