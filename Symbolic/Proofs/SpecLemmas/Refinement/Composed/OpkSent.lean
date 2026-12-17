/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
public import Mathlib.Tactic.Basic
import Symbolic.Proofs.DyWP.CompStepWP
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad

/-!
# Public Network Availability of Stored One-Time Prekeys

Defines `OpkNetOK` (every stored one-time prekey record has its DH public key on the network),
proves preservation across every `Move.act`, and deduces `bobOpkPk_known`.
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement

open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.PQKem DY.Signature DY.X25519
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH
open DY.Libsignal.Composed
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompTrace

/-! ## `OpkNetOK` invariant and single-step lemmas -/

/-- Every stored one-time prekey record has its public key on the network. -/
@[expose] def OpkNetOK (tr : ExecTrace) : Prop :=
  ∀ p sk i, PQXDHStoredAt tr p { kind := .oneTimePrekey, sk } i → ∃ j, NetMsgAt (DiffieHellman.dhPk sk) j tr

theorem opkNetOK_nil : OpkNetOK (Trace.nil : ExecTrace) := fun _ _ _ h => by
  simp only [PQXDHStoredAt, DY.Trace.at?, DY.Trace.nil_length_not_lt, ↓reduceDIte, reduceCtorEq] at h

theorem opkNetOK_append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} (hok : OpkNetOK tr) (e : E)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHStEntry) = none) :
    OpkNetOK (tr.append e) := fun p sk i h =>
  let ⟨j, hj⟩ := hok p sk i (pqxdhStoredAt_append_other hnone h)
  ⟨j, hj.mono (Trace.append_le tr e)⟩

private theorem ok_pqSt {tr : ExecTrace} (hok : OpkNetOK tr) (me : Participant)
    (st₀ : PQXDHState) (hk : st₀.kind ≠ .oneTimePrekey) : OpkNetOK (tr.append (PQStE me st₀)) :=
  fun p sk i h => by
    rcases pqxdhStoredAt_append_same h with ⟨_, h0⟩ | ⟨_, _, hst⟩
    · let ⟨j, hj⟩ := hok p sk i h0; exact ⟨j, hj.mono (Trace.append_le tr _)⟩
    · exact absurd (hst ▸ rfl) hk

private theorem ok_net (tr : ExecTrace) (m : Bytes) (h : OpkNetOK tr) : OpkNetOK (tr.append (NetE m)) :=
  opkNetOK_append_other h (NetE m) rfl
private theorem ok_rnd (tr : ExecTrace) (n : Nat) (h : OpkNetOK tr) : OpkNetOK (tr.append (RndE n)) :=
  opkNetOK_append_other h (RndE n) rfl
private theorem ok_pqEv (tr : ExecTrace) (e : PQXDHEvent) (h : OpkNetOK tr) : OpkNetOK (tr.append (PQEvE e)) :=
  opkNetOK_append_other h (PQEvE e) rfl
private theorem ok_trEv (tr : ExecTrace) (e : TREvent) (h : OpkNetOK tr) : OpkNetOK (tr.append (TREvE e)) :=
  opkNetOK_append_other h (TREvE e) rfl
private theorem ok_cEv (tr : ExecTrace) (e : ComposedEvent) (h : OpkNetOK tr) : OpkNetOK (tr.append (CEvE e)) :=
  opkNetOK_append_other h (CEvE e) rfl
private theorem ok_trSt (tr : ExecTrace) (p : Participant) (s : TRState) (h : OpkNetOK tr) :
    OpkNetOK (tr.append (TRStE p s)) := opkNetOK_append_other h (TRStE p s) rfl

/-! ## Preservation across protocol actions -/

theorem OpkNetOK.preserves_logEvent_pq (ev : PQXDHEvent) : CompTrace.Preserves OpkNetOK (ProtocolEvent.logEvent ev) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_logEvent_pq (ok_pqEv · ev)

theorem OpkNetOK.preserves_sendMessage (msg : Bytes) : CompTrace.Preserves OpkNetOK (Network.sendMessage msg) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_sendMessage ok_net msg

theorem OpkNetOK.preserves_registerIdentity (p : Participant) : CompTrace.Preserves OpkNetOK (registerIdentity p) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_registerIdentity ok_net ok_rnd (fun t _ _ _ => ok_pqEv t _)
    (fun _ p _ h => ok_pqSt h p _ (by rintro ⟨⟩)) p

theorem OpkNetOK.preserves_genSignedPrekey (b : Participant) (idStateIdx : Nat) :
    CompTrace.Preserves OpkNetOK (genSignedPrekey b idStateIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_genSignedPrekey ok_net ok_rnd (fun t _ _ => ok_pqEv t _)
    (fun _ p _ h => ok_pqSt h p _ (by rintro ⟨⟩)) b idStateIdx

theorem OpkNetOK.preserves_genPQPrekey (b : Participant) (idStateIdx : Nat) :
    CompTrace.Preserves OpkNetOK (genPQPrekey b idStateIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_genPQPrekey ok_net ok_rnd (fun t _ _ => ok_pqEv t _)
    (fun _ p _ h => ok_pqSt h p _ (by rintro ⟨⟩)) b idStateIdx

theorem OpkNetOK.preserves_aliceStart (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles) :
    CompTrace.Preserves OpkNetOK (aliceStart a b idStateIdx regIdxB bh) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_aliceStart ok_net ok_rnd
    (fun t _ _ _ _ _ _ _ _ _ _ => ok_pqEv t _) ok_trEv ok_cEv ok_trSt a b idStateIdx regIdxB bh

theorem OpkNetOK.preserves_bobStart (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    CompTrace.Preserves OpkNetOK (bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_bobStart ok_net ok_rnd (fun t _ _ => ok_pqEv t _)
    (fun t _ _ _ _ _ _ _ _ _ _ => ok_pqEv t _) ok_trEv ok_cEv ok_trSt b a kh regIdxA mh pqIdx spqrMsgIdx

theorem OpkNetOK.preserves_messageEncrypt (me : Participant) (stH coinsLen pqIdx : Nat) :
    CompTrace.Preserves OpkNetOK (messageEncrypt me stH coinsLen pqIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_messageEncrypt ok_net ok_rnd ok_trEv ok_trSt me stH coinsLen pqIdx

theorem OpkNetOK.preserves_messageEncryptAbort (me : Participant) (stH : Nat) :
    CompTrace.Preserves OpkNetOK (messageEncryptAbort me stH) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_messageEncryptAbort ok_rnd me stH

theorem OpkNetOK.preserves_messageDecrypt (me : Participant) (stH msgH pqIdx : Nat) (spqrMsgIdx : UInt32) :
    CompTrace.Preserves OpkNetOK (messageDecrypt me stH msgH pqIdx spqrMsgIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_messageDecrypt ok_net ok_rnd ok_trEv ok_trSt me stH msgH pqIdx spqrMsgIdx

theorem OpkNetOK.preserves_messageDecryptSkipped (me : Participant) (stH msgH evH pqIdx : Nat) (spqrMsgIdx : UInt32) :
    CompTrace.Preserves OpkNetOK (messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_messageDecryptSkipped ok_net ok_trEv ok_trSt me stH msgH evH pqIdx spqrMsgIdx

theorem OpkNetOK.preserves_exposeKey (me : Participant) (stH : Nat) (k : KeyComponent) :
    CompTrace.Preserves OpkNetOK (exposeKey me stH k) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_exposeKey ok_net ok_trEv me stH k

theorem OpkNetOK.preserves_exposeSpqr (me : Participant) (stH : Nat) :
    CompTrace.Preserves OpkNetOK (exposeSpqr me stH) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_exposeSpqr ok_net ok_trEv me stH

theorem OpkNetOK.preserves_exposeSkipped (evH : Nat) :
    CompTrace.Preserves OpkNetOK (exposeSkipped evH) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_exposeSkipped ok_net ok_trEv evH

theorem OpkNetOK.preserves_compromiseIK (p : Participant) (stateIdx : Nat) :
    CompTrace.Preserves OpkNetOK (compromiseIK p stateIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_compromiseIK ok_net (fun t _ _ => ok_pqEv t _) p stateIdx

theorem OpkNetOK.preserves_compromiseSPK (b : Participant) (stateIdx : Nat) :
    CompTrace.Preserves OpkNetOK (compromiseSPK b stateIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_compromiseSPK ok_net (fun t _ _ => ok_pqEv t _) b stateIdx

theorem OpkNetOK.preserves_compromisePQSPK (b : Participant) (stateIdx : Nat) :
    CompTrace.Preserves OpkNetOK (compromisePQSPK b stateIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_compromisePQSPK ok_net (fun t _ _ => ok_pqEv t _) b stateIdx

theorem OpkNetOK.preserves_compromiseOPK (b : Participant) (stateIdx : Nat) :
    CompTrace.Preserves OpkNetOK (compromiseOPK b stateIdx) :=
  Symbolic.Proofs.DyWP.CompStepWP.preserves_compromiseOPK ok_net (fun t _ _ => ok_pqEv t _) b stateIdx

theorem OpkNetOK.preserves_genOneTimePrekey (b : Participant) :
    CompTrace.Preserves OpkNetOK (genOneTimePrekey b) := fun tr hok => by
  unfold DY.Libsignal.PQXDH.genOneTimePrekey
  simp only [DY.Random.genRand_eq_1, DY.ProtocolEvent.logEvent_eq_1,
    DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1,
    DY.Traceful.run_bind, DY.Traceful.run_mk, DY.Traceful.run_pure]
  intro p sk i h
  have h1 := pqxdhStoredAt_append_other (e := NetE (DiffieHellman.dhPk _)) rfl h
  rcases pqxdhStoredAt_append_same h1 with ⟨_, h0⟩ | ⟨_, _, hst⟩
  · obtain ⟨j, hj⟩ := ok_pqEv _ _ (ok_rnd _ 32 hok) p sk i h0
    exact ⟨j, (hj.mono (Trace.append_le _ _)).mono (Trace.append_le _ _)⟩
  · cases hst; exact ⟨_, Trace.at?_append _ (NetE _)⟩

/-! ## Model moves preserve `OpkNetOK` -/

theorem OpkNetOK.next {tr : ExecTrace} (m : Move) (h : OpkNetOK tr) : OpkNetOK (m.next tr) := by
  have bu : ∀ {α : Type} {x : Traceful α},
      CompTrace.Preserves OpkNetOK x → CompTrace.Preserves OpkNetOK (x >>= fun _ => Pure.pure ()) :=
    fun hx => CompTrace.Preserves.bind hx fun _ => CompTrace.Preserves.pure ()
  suffices CompTrace.Preserves OpkNetOK m.act from this tr h
  cases m with
  | setup a b withOpk =>
    refine CompTrace.Preserves.bind (OpkNetOK.preserves_registerIdentity a) fun _ =>
      CompTrace.Preserves.bind (OpkNetOK.preserves_registerIdentity b) fun hB =>
      CompTrace.Preserves.bind (OpkNetOK.preserves_genSignedPrekey b hB) fun _ =>
      CompTrace.Preserves.bind (OpkNetOK.preserves_genPQPrekey b hB) fun _ => ?_
    cases withOpk with
    | false => exact CompTrace.Preserves.pure ()
    | true => exact bu (OpkNetOK.preserves_genOneTimePrekey b)
  | aliceStart a b i r h _ => exact bu (OpkNetOK.preserves_aliceStart a b i r h)
  | bobStart b a kh r mh pq sp _ => exact bu (OpkNetOK.preserves_bobStart b a kh r mh pq sp)
  | encrypt me s c pq _ => exact bu (OpkNetOK.preserves_messageEncrypt me s c pq)
  | encryptAbort me s => exact bu (OpkNetOK.preserves_messageEncryptAbort me s)
  | encryptFail me s c =>
    exact CompTrace.Preserves.bind CompTrace.Preserves.traceLength fun n =>
      bu (OpkNetOK.preserves_messageEncrypt me s c (n + 3))
  | decrypt me s m pq sp _ => exact bu (OpkNetOK.preserves_messageDecrypt me s m pq sp)
  | decryptSkipped me s m e pq sp _ => exact bu (OpkNetOK.preserves_messageDecryptSkipped me s m e pq sp)
  | reject _ => exact CompTrace.Preserves.pure _
  | compromiseIK p s => exact bu (OpkNetOK.preserves_compromiseIK p s)
  | compromiseSPK b s => exact bu (OpkNetOK.preserves_compromiseSPK b s)
  | compromisePQSPK b s => exact bu (OpkNetOK.preserves_compromisePQSPK b s)
  | compromiseOPK b s => exact bu (OpkNetOK.preserves_compromiseOPK b s)
  | exposeKey me s k => exact bu (OpkNetOK.preserves_exposeKey me s k)
  | exposeSpqr me s => exact bu (OpkNetOK.preserves_exposeSpqr me s)
  | exposeSkipped e => exact bu (OpkNetOK.preserves_exposeSkipped e)
  | attackerSend msg => exact bu (OpkNetOK.preserves_sendMessage msg)
  | brkDH => exact OpkNetOK.preserves_logEvent_pq .BrokenDH
  | brkKEM => exact OpkNetOK.preserves_logEvent_pq .BrokenKEM

theorem OpkNetOK.of_reachable {tr : ExecTrace} (h : tr.Reachable reachability) : OpkNetOK tr :=
  composed_reachable_induction opkNetOK_nil (fun m _ _ hok => ok_net _ m hok)
    OpkNetOK.preserves_registerIdentity
    (Symbolic.Proofs.DyWP.CompStepWP.preserves_registerCorruptIdentity
      (fun t _ _ _ => ok_pqEv t _) (fun t _ _ => ok_pqEv t _))
    OpkNetOK.preserves_genSignedPrekey OpkNetOK.preserves_genPQPrekey
    OpkNetOK.preserves_genOneTimePrekey OpkNetOK.preserves_aliceStart OpkNetOK.preserves_bobStart
    OpkNetOK.preserves_messageEncrypt OpkNetOK.preserves_messageEncryptAbort
    OpkNetOK.preserves_messageDecrypt OpkNetOK.preserves_messageDecryptSkipped
    OpkNetOK.preserves_exposeKey OpkNetOK.preserves_exposeSpqr OpkNetOK.preserves_exposeSkipped
    OpkNetOK.preserves_compromiseIK OpkNetOK.preserves_compromiseSPK
    OpkNetOK.preserves_compromisePQSPK OpkNetOK.preserves_compromiseOPK
    (OpkNetOK.preserves_logEvent_pq _) (OpkNetOK.preserves_logEvent_pq _)
    (Symbolic.Proofs.DyWP.CompStepWP.preserves_invertDH ok_net)
    (Symbolic.Proofs.DyWP.CompStepWP.preserves_invertKEM ok_net) h

/-! ## `bobOpkPk` is attacker-known -/

/-- Under `OpkNetOK tr`, the one-time prekey public key returned by `bobOpkPk` is attacker-known. -/
theorem bobOpkPk_known {b : Participant} {h : BobKeyHandles} {tr : ExecTrace} {t : Bytes}
    (hs : OpkNetOK tr) (ht : t ∈ (bobOpkPk b h tr).toList) : t.AttackerKnows tr := by
  unfold bobOpkPk at ht
  rcases hopk : h.opk with _ | i <;> rw [hopk] at ht; · cases ht
  rcases hk : ((getKey b i .oneTimePrekey).run tr).1 with _ | sk
  · simp only [Option.bind_some, hk, Option.map_none] at ht; cases ht
  · simp only [Option.bind_some, hk, Option.map_some, Option.mem_toList, Option.some.injEq] at ht
    subst ht
    have hst : PQXDHStoredAt tr b { kind := .oneTimePrekey, sk } i := by
      unfold DY.Libsignal.PQXDH.getKey at hk
      rw [run_bind_fst, getLocalState_pq_fst, getLocalState_pq_snd] at hk
      unfold PQXDHStoredAt
      rcases he : (tr.at? i : Option PQXDHStEntry) with _ | ⟨⟨p, ⟨k, s⟩⟩⟩ <;> rw [he] at hk
      · cases hk
      · dsimp only at hk; by_cases hp : p = b
        · subst hp; simp only [↓reduceIte, _root_.guard, run_bind_fst] at hk
          split_ifs at hk with hk'
          · subst hk'; simp only [DY.Traceful.run_pure, Option.some.injEq] at hk; subst hk; rfl
          · simp only [DY.Traceful.run_failure, reduceCtorEq] at hk
        · simp only [hp, ↓reduceIte] at hk; cases hk
    exact (hs b sk i hst).choose_spec.attackerKnows

end DY.Libsignal.Composed.Refinement
