/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import Symbolic.Specifications.Model.EquationalTheory.Kem
public import Symbolic.Proofs.Swarm.COMPOSED.CompInvDefs
import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.ProtocolEvent
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.DyWP.ComposedWP

/-!
# Composed PQXDH-Side Invariant Preservation

Proves preservation of `SpqrInv` across the network, identity registration, prekey generation,
`aliceStart`, key compromise, cryptographic break, and public-key inversion transitions of
`DY.Libsignal.Composed`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.COMPOSED.CompPresPQXDH

open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.PQKem DY.Signature DY.X25519
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH hiding x25519LowOrder
open DY.Libsignal.Composed
open Symbolic.Swarm.COMPOSED.CompKeyInversion
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.COMPOSED.CompInv.CompPubInv
open Symbolic.Proofs.Swarm.COMPOSED.CompStep

/-! ## Trace-Append Characterizations and Re-exports -/

abbrev proj_inj := @CompTrace.proj_inj_eq
abbrev at?_append_of_lt := @CompTrace.at?_append_of_lt
abbrev at?_append_eq := @CompTrace.at?_append_here
abbrev at?_append_cases := @CompTrace.at?_append_cases

theorem randAt_here (tr : ExecTrace) (n : Nat) :
    RandAt (tr.append (RndE n)) tr.length n := Trace.at?_append tr (RndE n)

theorem trStoredAt_append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    {me : Participant} {st : TRState} {idx : Nat} (h : TRStoredAt (tr.append e) me st idx)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none) :
    TRStoredAt tr me st idx := CompTrace.trStateStoredAt_append_other hnone h

theorem eventLoggedAt_append_ev_iff {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {ev₀ ev : Ev} {i : Nat} :
    (tr.append (⟨ev₀⟩ : ProtocolEvent.ExecEntryT Ev)).EventLoggedAt ev i ↔
    (i < tr.length ∧ tr.EventLoggedAt ev i) ∨ (i = tr.length ∧ ev₀ = ev) :=
  ⟨CompTrace.eventLoggedAt_append_same,
   fun h => h.elim (fun ⟨_, h⟩ => evAt_mono (Trace.append_le tr _) h)
     (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ CompTrace.eventLoggedAt_here tr ev₀)⟩

theorem eventLoggedAt_append_other {E Ev : Type}
    [ExecTraceTypes.Has E] [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {e : E} {ev : Ev} {i : Nat} (h : (tr.append e).EventLoggedAt ev i)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (ProtocolEvent.ExecEntryT Ev)) = none) :
    tr.EventLoggedAt ev i := CompTrace.eventLoggedAt_append_other hnone h

@[scoped simp] theorem baseAttackerKnows_append_net (tr : ExecTrace) (msg x : Bytes) :
    Trace.BaseAttackerKnows (tr.append (NetE msg)) x ↔
    x = msg ∨ Trace.BaseAttackerKnows tr x := CompTrace.baseAttackerKnows_append_net tr msg x

@[scoped simp] theorem baseAttackerKnows_append_rnd (tr : ExecTrace) (n : Nat) (x : Bytes) :
    Trace.BaseAttackerKnows (tr.append (RndE n)) x ↔ Trace.BaseAttackerKnows tr x :=
  CompTrace.baseAttackerKnows_append_rnd tr n x

@[scoped simp] theorem baseAttackerKnows_append_trEv (tr : ExecTrace) (ev : TREvent) (x : Bytes) :
    Trace.BaseAttackerKnows (tr.append (TREvE ev)) x ↔ Trace.BaseAttackerKnows tr x :=
  CompTrace.baseAttackerKnows_append_trEv tr ev x

@[scoped simp] theorem baseAttackerKnows_append_ev (tr : ExecTrace) (ev : PQXDHEvent) (x : Bytes) :
    Trace.BaseAttackerKnows (tr.append (EvE ev)) x ↔ Trace.BaseAttackerKnows tr x :=
  CompTrace.baseAttackerKnows_append_pqEv tr ev x

@[scoped simp] theorem baseAttackerKnows_append_cEv (tr : ExecTrace) (ev : ComposedEvent) (x : Bytes) :
    Trace.BaseAttackerKnows (tr.append (CEvE ev)) x ↔ Trace.BaseAttackerKnows tr x :=
  CompTrace.baseAttackerKnows_append_cEv tr ev x

@[scoped simp] theorem baseAttackerKnows_append_trSt (tr : ExecTrace) (me : Participant)
    (st : TRState) (x : Bytes) :
    Trace.BaseAttackerKnows (tr.append (TRStE me st)) x ↔ Trace.BaseAttackerKnows tr x :=
  CompTrace.baseAttackerKnows_append_trSt tr me st x

@[scoped simp] theorem baseAttackerKnows_append_st (tr : ExecTrace) (me : Participant)
    (st : PQXDHState) (x : Bytes) :
    Trace.BaseAttackerKnows (tr.append (StE me st)) x ↔ Trace.BaseAttackerKnows tr x :=
  CompTrace.baseAttackerKnows_append_pqSt tr me st x

theorem append_net {tr : ExecTrace} (hinv : SpqrInv tr) {msg : Bytes}
    (hmsg : Pub (tr.append (NetE msg)) msg) : SpqrInv (tr.append (NetE msg)) :=
  hinv.append_net hmsg

theorem append_net_of_pub {tr : ExecTrace} (hinv : SpqrInv tr) {msg : Bytes}
    (hmsg : Pub tr msg) : SpqrInv (tr.append (NetE msg)) :=
  hinv.append_net (hmsg.mono (Trace.append_le tr (NetE msg)))

theorem append_rnd {tr : ExecTrace} (hinv : SpqrInv tr) (n : Nat) :
    SpqrInv (tr.append (RndE n)) := hinv.append_rnd n

theorem append_st {tr : ExecTrace} (hinv : SpqrInv tr) {me : Participant}
    {st : PQXDHState} (hok : KindOK tr me st) : SpqrInv (tr.append (StE me st)) :=
  hinv.append_st hok

abbrev run_bind_fst := @CompTrace.run_bind_fst
abbrev run_bind_snd := @CompTrace.run_bind_snd
abbrev run_bind_assoc_snd := @CompTrace.run_bind_assoc_snd
abbrev run_pure_bind_snd := @CompTrace.run_pure_bind_snd
abbrev run_genRand_bind_snd := @CompTrace.run_genRand_bind_snd
abbrev getLocalState_fst := @CompTrace.getLocalState_pq_fst
abbrev getLocalState_snd := @CompTrace.getLocalState_pq_snd
abbrev bind_guardOnTrace_at := @CompTrace.CompRun.bind_guardOnTrace_at
abbrev receiveMessage_fst := @CompTrace.receiveMessage_fst
abbrev receiveMessage_snd := @CompTrace.receiveMessage_snd
abbrev bind_lookupIdentity_at := @CompTrace.bind_lookupIdentity_at
abbrev aliceOut := @CompTrace.aliceOut
abbrev aliceHandshakeJp := @CompTrace.aliceHandshakeJp
abbrev bind_aliceHandshakeJp_at := @CompTrace.bind_aliceHandshakeJp_at

theorem bind_getKey_at {Inv : ExecTrace → Prop} {α : Type}
    (p : Participant) (stateIdx : Nat) (kind : KeyKind) {f : Bytes → Traceful α} (tr : ExecTrace)
    (hInv : Inv tr) (hf : ∀ sk, StoredAt tr p { kind, sk } stateIdx → Inv ((f sk).run tr).2.val) :
    Inv (((getKey p stateIdx kind >>= f).run tr).2.val) :=
  CompTrace.bind_getKey_at p stateIdx kind tr hInv hf

theorem NetAt.baseAttackerKnows {tr : ExecTrace} {msg : Bytes} {idx : Nat}
    (h : NetAt tr msg idx) : Trace.BaseAttackerKnows tr msg := CompTrace.NetMsgAt.baseAttackerKnows h

theorem NetAt.attackerKnows {tr : ExecTrace} {msg : Bytes} {idx : Nat}
    (h : NetAt tr msg idx) : msg.AttackerKnows tr := CompTrace.NetMsgAt.attackerKnows h

theorem bind_receiveMessage_at {Inv : ExecTrace → Prop} {α : Type} (h : Nat)
    {f : Bytes → Traceful α} (tr : ExecTrace) (hInv : Inv tr)
    (hf : ∀ msg, NetAt tr msg h → msg.AttackerKnows tr → Inv ((f msg).run tr).2.val) :
    Inv (((Network.receiveMessage h >>= f).run tr).2.val) :=
  CompTrace.bind_receiveMessage_at h tr hInv hf

theorem bind_aliceHandshake_at {Inv : ExecTrace → Prop} {α : Type}
    (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles)
    {f : AliceHandshakeOut → Traceful α} (tr : ExecTrace) (hInv : Inv tr)
    (habort : Inv (tr.append (RndE 32)))
    (hf : ∀ (ikA ikB vkB spk spkSig pqpk pqpkSig : Bytes) (opk : Option Bytes) (honest : Bool),
      StoredAt tr a { kind := .identity, sk := ikA } idStateIdx →
      tr.EventLoggedAt (PQXDHEvent.IdentityRegistered b ikB vkB honest) regIdxB →
      spkSig.AttackerKnows tr → pqpkSig.AttackerKnows tr →
      Signature.verify vkB (encodeEC spk) spkSig = true →
      Signature.verify vkB (encodeKEM pqpk) pqpkSig = true →
      Inv ((f (aliceOut tr ikA ikB spk pqpk opk)).run ((tr.append (RndE 32)).append (RndE 32))).2.val) :
    Inv (((aliceHandshake a b idStateIdx regIdxB bh >>= f).run tr).2.val) :=
  CompTrace.bind_aliceHandshake_at a b idStateIdx regIdxB bh tr hInv habort
    fun ikA ikB vkB spk spkSig pqpk pqpkSig opk honest hstA hregB _ hspkSig _ hpqSig hv1 hv2 _ _ _ =>
      hf ikA ikB vkB spk spkSig pqpk pqpkSig opk honest hstA hregB
        hspkSig.attackerKnows hpqSig.attackerKnows hv1 hv2

theorem dhSkOf_eq_some {pk sk : Bytes} (h : extractDhSecretKey pk = some sk) :
    pk = DiffieHellman.dhPk sk := by
  dsimp only [extractDhSecretKey] at h
  have hp := Bytes.pack_view? DiffieHellman.DhPk.SubF pk
  rcases hpk : pk.view? DiffieHellman.DhPk.SubF with _ | ⟨_⟩
  · rw [hpk] at h; cases h
  · rw [hpk] at h hp; injection h with hsk; subst hsk; exact hp.symm

theorem kemPkInvert_eq_some {pk sk : Bytes} (h : PQKem.invertKemPublicKey pk = some sk) :
    pk = PQKem.kemPk sk := by
  dsimp only [PQKem.invertKemPublicKey] at h
  have hp := Bytes.pack_view? PQKem.Pk.SubF pk
  rcases hpk : pk.view? PQKem.Pk.SubF with _ | ⟨_⟩
  · rw [hpk] at h; cases h
  · rw [hpk] at h hp; injection h with hsk; subst hsk; exact hp.symm

private theorem eventLogged_of_someEventB {tr : ExecTrace} {p : PQXDHEvent → Bool}
    (h : (DY.Libsignal.PQXDH.anyEventOnTrace DY.Libsignal.PQXDH.PQXDHEvent) tr p = true) :
    ∃ ev i, tr.EventLoggedAt ev i ∧ p ev = true := by
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, List.any_eq_true] at h
  obtain ⟨i, _, hm⟩ := h
  rcases he : (tr.at? i : Option EvEntry) with _ | ⟨⟨ev⟩⟩ <;> rw [he] at hm
  · cases hm
  · exact ⟨ev, i, (DY.Trace.EventLoggedAt_eq_1 _ _ _).mpr he, hm⟩

theorem eventLogged_of_brokenDHB {tr : ExecTrace} (h : brokenDHB tr = true) :
    tr.EventLogged PQXDHEvent.BrokenDH := by
  obtain ⟨ev, i, hev, _⟩ := eventLogged_of_someEventB h
  cases ev <;> try contradiction
  exact ⟨i, hev⟩

theorem eventLogged_of_brokenKEMB {tr : ExecTrace} (h : brokenKEMB tr = true) :
    tr.EventLogged PQXDHEvent.BrokenKEM := by
  obtain ⟨ev, i, hev, _⟩ := eventLogged_of_someEventB h
  cases ev <;> try contradiction
  exact ⟨i, hev⟩

end Symbolic.Swarm.COMPOSED.CompPresPQXDH

namespace Symbolic.Swarm.COMPOSED.CompInv

open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.PQKem DY.Signature DY.X25519
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH hiding x25519LowOrder
open DY.Libsignal.Composed
open Symbolic.Swarm.COMPOSED.CompKeyInversion
open Symbolic.Swarm.COMPOSED.CompInv.CompPubInv
open Symbolic.Swarm.COMPOSED.CompPresPQXDH
open Symbolic.Proofs.Swarm.COMPOSED.CompStep
open Symbolic.Proofs.DyWP

/-! ## Private Event-Append Helpers -/

private theorem append_len {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    (tr.append e).length = tr.length + 1 := by
  simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem append_expose_ev {tr : ExecTrace} (hinv : SpqrInv tr) {ev : PQXDHEvent}
    (hno_ir : ∀ p ik vkp hon, ev ≠ .IdentityRegistered p ik vkp hon := by intro _ _ _ _ h; cases h)
    (hno_ad : ∀ a b ikA ikB spk pqpk opk ek ct keys,
      ev ≠ .AliceDone a b ikA ikB spk pqpk opk ek ct keys := by intro _ _ _ _ _ _ _ _ _ _ h; cases h)
    (hno_bd : ∀ b a ikB ikA spk pqpk opk ek ct keys,
      ev ≠ .BobDone b a ikB ikA spk pqpk opk ek ct keys := by intro _ _ _ _ _ _ _ _ _ _ h; cases h)
    (hno_co : ∀ b o, ev = .CompromisedOPK b o → opkUsedB tr b o = false := by intro _ _ h; cases h) :
    SpqrInv (tr.append (EvE ev)) :=
  hinv.append_ev (fun p ik vkp h => (hno_ir p ik vkp true h).elim)
    (fun p ik vkp h => hno_ir p ik vkp false h)
    (fun _ _ _ _ _ _ _ _ _ _ h => (hno_ad _ _ _ _ _ _ _ _ _ _ h).elim)
    (fun _ _ _ _ _ _ _ _ _ _ h => (hno_bd _ _ _ _ _ _ _ _ _ _ h).elim)
    (hinv.opkOrder.append_ev (fun _ _ _ _ _ _ _ _ _ _ h => (hno_bd _ _ _ _ _ _ _ _ _ _ h).elim)
      (fun b o h => not_loggedBefore_opkUsed_of_opkUsedB_eq_false (hno_co b o h)))

/-! ## Registration, Prekey, Compromise, Break, and Inversion Transitions -/

theorem preserves_net (msg : Bytes) (tr : ExecTrace) (hPre : msg.AttackerKnows tr)
    (hinv : SpqrInv tr) : SpqrInv ((Network.sendMessage msg).run tr).2.val := by
  rw [CompTrace.CompRun.run_sendMessage_snd]
  exact append_net_of_pub hinv (Pub.of_attackerKnows hinv hPre)

theorem preserves_registerIdentity (p : Participant) :
    Preserves SpqrInv (registerIdentity p) := fun tr hinv =>
  step_registerIdentity p hinv <| by
    let s := rnd tr.length 32; let tr1 := tr.append (RndE 32)
    let tr2 := tr1.append (EvE (.IdentityRegistered p (dhPk s) (Signature.vk s) true))
    have hik : IKAt tr2 p s := ⟨tr.length, rfl, (randAt_here tr 32).mono (by dy_le), by
      rw [show tr.length + 1 = tr1.length by simp [tr1, append_len]]
      exact CompTrace.eventLoggedAt_here tr1 _⟩
    have hinv2 : SpqrInv tr2 :=
      (append_rnd hinv 32).append_ev (fun _ _ _ hEq => by cases hEq; exact ⟨s, hik, rfl, rfl⟩)
        nofun nofun nofun ((hinv.opkOrder.append_other rfl).append_ev
          (fun _ _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h))
    exact append_st (st := { kind := .identity, sk := s })
      (append_net_of_pub (append_net_of_pub hinv2 (.dhPub (.inl ⟨p, hik⟩)))
        (.vkPub (hik.mono (by dy_le)))) (hik.mono (by dy_le))

theorem preserves_registerCorruptIdentity (p : Participant) (skIdx : Nat) :
    Preserves SpqrInv (registerCorruptIdentity p skIdx) := fun tr hinv => by
  unfold registerCorruptIdentity
  refine bind_guardOnTrace_at _ tr hinv fun _ => bind_receiveMessage_at skIdx tr hinv fun sk _ _ => ?_
  rw [CompTrace.CompRun.run_logEvent_bind_snd, DY.ProtocolEvent.logEvent_eq_1,
    run_bind_snd, DY.appendEntry_eq_1, Traceful.run_mk, Traceful.run_pure]
  let tr1 := tr.append (EvE (.IdentityRegistered p (dhPk sk) (Signature.vk sk) false))
  let tr2 := tr1.append (EvE (.CompromisedIK p (dhPk sk)))
  have hno := fun {ev : PQXDHEvent} {i : Nat}
      (h1 : ev ≠ .CompromisedIK p (dhPk sk))
      (h2 : ev ≠ .IdentityRegistered p (dhPk sk) (Signature.vk sk) false)
      (h : tr2.EventLoggedAt ev i) =>
    (eventLoggedAt_append_ev_iff.mp h).elim
      (fun ⟨_, h'⟩ => (eventLoggedAt_append_ev_iff.mp h').elim
        (fun ⟨_, h0⟩ => h0) (fun ⟨_, heq⟩ => (h2 heq.symm).elim))
      (fun ⟨_, heq⟩ => (h1 heq.symm).elim)
  refine hinv.of_le (by dy_le)
    (fun x hx => .inl ((baseAttackerKnows_append_ev tr _ x).mp
      ((baseAttackerKnows_append_ev tr1 _ x).mp hx)))
    (fun _ _ _ h => .inl (CompTrace.pqxdhStoredAt_append_other rfl
      (CompTrace.pqxdhStoredAt_append_other rfl h)))
    (fun _ _ _ h => .inl (trStoredAt_append_other (trStoredAt_append_other h rfl) rfl))
    (fun _ _ _ _ _ _ _ h => .inl (eventLoggedAt_append_other
      (eventLoggedAt_append_other h rfl) rfl))
    (fun _ _ _ _ h => .inl (hno nofun nofun h))
    (fun _ _ _ _ h => by
      rcases eventLoggedAt_append_ev_iff.mp h with ⟨_, h'⟩ | ⟨_, hEq⟩
      · rcases eventLoggedAt_append_ev_iff.mp h' with ⟨_, h0⟩ | ⟨rfl, hEq⟩
        · exact .inl h0
        · cases hEq; exact .inr (by
            rw [show tr.length + 1 = tr1.length by simp [tr1, append_len]]
            exact CompTrace.eventLoggedAt_here tr1 _)
      · cases hEq)
    (fun _ _ _ _ _ _ _ _ _ _ _ h => .inl (hno nofun nofun h))
    (fun _ _ _ _ _ _ _ _ _ _ _ h => .inl (hno nofun nofun h))
    ((hinv.opkOrder.append_ev (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ h => by cases h)).append_ev
      (fun _ _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h))

theorem preserves_genSignedPrekey (b : Participant) (idStateIdx : Nat) :
    Preserves SpqrInv (genSignedPrekey b idStateIdx) := fun tr hinv =>
  step_genSignedPrekey b idStateIdx hinv fun ik hst => by
    have hik := hinv.stOK b { kind := .identity, sk := ik } idStateIdx hst
    let spk := rnd tr.length 32; let tr1 := tr.append (RndE 32); let tr2 := tr1.append (RndE 64)
    let tr3 := tr2.append (EvE (.SignedPrekeyPublished b (dhPk spk)))
    have hspk3 : SPKAt tr3 b spk := ⟨tr.length, rfl, (randAt_here tr 32).mono (by dy_le),
      by rw [show tr.length + 1 = tr1.length by simp [tr1, append_len]]
         exact (randAt_here tr1 64).mono (by dy_le),
      by rw [show tr.length + 2 = tr2.length by simp [tr2, tr1, append_len]]
         exact CompTrace.eventLoggedAt_here tr2 _⟩
    have hinv4 := append_st (st := { kind := .signedPrekey, sk := spk })
      (append_expose_ev (append_rnd (append_rnd hinv 32) 64)) hspk3
    exact append_net_of_pub
      (append_net_of_pub hinv4 (.dhPub (.inr (.inl ⟨b, hspk3.mono (by dy_le)⟩))))
      (.sigHonest _ _ ⟨b, hik.mono (by dy_le), .inl ⟨spk, hspk3.mono (by dy_le), rfl⟩⟩)

theorem preserves_genPQPrekey (b : Participant) (idStateIdx : Nat) :
    Preserves SpqrInv (genPQPrekey b idStateIdx) := fun tr hinv =>
  step_genPQPrekey b idStateIdx hinv fun ik hst => by
    have hik := hinv.stOK b { kind := .identity, sk := ik } idStateIdx hst
    let pqsk := rnd tr.length 64; let tr1 := tr.append (RndE 64); let tr2 := tr1.append (RndE 64)
    let tr3 := tr2.append (EvE (.PQPrekeyPublished b (kemPk pqsk)))
    have hpq3 : PQAt tr3 b pqsk := ⟨tr.length, rfl, (randAt_here tr 64).mono (by dy_le),
      by rw [show tr.length + 1 = tr1.length by simp [tr1, append_len]]
         exact (randAt_here tr1 64).mono (by dy_le),
      by rw [show tr.length + 2 = tr2.length by simp [tr2, tr1, append_len]]
         exact CompTrace.eventLoggedAt_here tr2 _⟩
    have hinv4 := append_st (st := { kind := .pqPrekey, sk := pqsk })
      (append_expose_ev (append_rnd (append_rnd hinv 64) 64)) hpq3
    exact append_net_of_pub
      (append_net_of_pub hinv4 (.kemPub ⟨b, hpq3.mono (by dy_le)⟩))
      (.sigHonest _ _ ⟨b, hik.mono (by dy_le), .inr ⟨pqsk, hpq3.mono (by dy_le), rfl⟩⟩)

theorem preserves_genOneTimePrekey (b : Participant) :
    Preserves SpqrInv (genOneTimePrekey b) := fun tr hinv =>
  step_genOneTimePrekey b <| by
    let opk := rnd tr.length 32; let tr1 := tr.append (RndE 32)
    let tr2 := tr1.append (EvE (.OneTimePrekeyPublished b (dhPk opk)))
    have hopk2 : OPKAt tr2 b opk := ⟨tr.length, rfl, (randAt_here tr 32).mono (by dy_le),
      by rw [show tr.length + 1 = tr1.length by simp [tr1, append_len]]
         exact CompTrace.eventLoggedAt_here tr1 _⟩
    have hinv3 := append_st (st := { kind := .oneTimePrekey, sk := opk })
      (append_expose_ev (append_rnd hinv 32)) hopk2
    exact append_net_of_pub hinv3 (.dhPub (.inr (.inr (.inl ⟨b, hopk2.mono (by dy_le)⟩))))

theorem preserves_compromiseIK (p : Participant) (stateIdx : Nat) :
    Preserves SpqrInv (compromiseIK p stateIdx) := fun tr hinv =>
  step_compromiseIK p stateIdx hinv fun sk hst => by
    have hik : IKAt tr p sk := hinv.stOK p { kind := .identity, sk } stateIdx hst
    have hik1 := hik.mono (tr' := tr.append (EvE (.CompromisedIK p (dhPk sk)))) (by dy_le)
    obtain ⟨_, rfl, _, _⟩ := hik
    exact append_net_of_pub (append_expose_ev hinv)
      (.rand (.inl ⟨p, hik1, CompTrace.eventLogged_here tr _⟩))

theorem preserves_compromiseSPK (b : Participant) (stateIdx : Nat) :
    Preserves SpqrInv (compromiseSPK b stateIdx) := fun tr hinv =>
  step_compromiseSPK b stateIdx hinv fun sk hst => by
    have hspk : SPKAt tr b sk := hinv.stOK b { kind := .signedPrekey, sk } stateIdx hst
    have hspk1 := hspk.mono (tr' := tr.append (EvE (.CompromisedSPK b (dhPk sk)))) (by dy_le)
    obtain ⟨_, rfl, _, _, _⟩ := hspk
    exact append_net_of_pub (append_expose_ev hinv)
      (.rand (.inr (.inl ⟨b, hspk1, CompTrace.eventLogged_here tr _⟩)))

theorem preserves_compromisePQSPK (b : Participant) (stateIdx : Nat) :
    Preserves SpqrInv (compromisePQSPK b stateIdx) := fun tr hinv =>
  step_compromisePQSPK b stateIdx hinv fun sk hst => by
    have hpq : PQAt tr b sk := hinv.stOK b { kind := .pqPrekey, sk } stateIdx hst
    have hpq1 := hpq.mono (tr' := tr.append (EvE (.CompromisedPQSPK b (kemPk sk)))) (by dy_le)
    obtain ⟨_, rfl, _, _, _⟩ := hpq
    exact append_net_of_pub (append_expose_ev hinv)
      (.rand (.inr (.inr (.inl ⟨b, hpq1, CompTrace.eventLogged_here tr _⟩))))

theorem preserves_compromiseOPK (b : Participant) (stateIdx : Nat) :
    Preserves SpqrInv (compromiseOPK b stateIdx) := fun tr hinv =>
  step_compromiseOPK b stateIdx hinv fun sk hst hopkF => by
    have hopk : OPKAt tr b sk := hinv.stOK b { kind := .oneTimePrekey, sk } stateIdx hst
    have hopk1 := hopk.mono (tr' := tr.append (EvE (.CompromisedOPK b (dhPk sk)))) (by dy_le)
    obtain ⟨_, rfl, _, _⟩ := hopk
    exact append_net_of_pub (append_expose_ev hinv (hno_co := by rintro _ _ ⟨⟩; exact hopkF))
      (.rand (.inr (.inr (.inr (.inl ⟨b, hopk1, CompTrace.eventLogged_here tr _⟩)))))

theorem preserves_breakDH : Preserves SpqrInv breakDH :=
  CompStepWP.preserves_breakDH fun _ hinv => append_expose_ev hinv

theorem preserves_breakKEM : Preserves SpqrInv breakKEM :=
  CompStepWP.preserves_breakKEM fun _ hinv => append_expose_ev hinv

theorem preserves_invertDH (pkIdx : Nat) : Preserves SpqrInv (invertDH pkIdx) := fun tr hinv =>
  step_invertDH pkIdx hinv fun pk sk hbrok hnet _ hdh => by
    have hpub_x := Pub.normalizeX25519Key hinv (hinv.netPub pk hnet.baseAttackerKnows)
    rw [dhSkOf_eq_some hdh] at hpub_x
    refine append_net_of_pub hinv ((Pub.inv_dhPk hinv hpub_x).elim (fun hcls => ?_) id)
    have ⟨_, _, hrnd⟩ : ∃ t n, sk = rnd t n := by
      rcases hcls with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ |
        ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact ⟨_, 32, rfl⟩
    rw [hrnd]
    exact .rand (.inr (.inr (.inr (.inr (.inl ⟨hrnd ▸ hcls, eventLogged_of_brokenDHB hbrok⟩)))))

theorem preserves_invertKEM (pkIdx : Nat) : Preserves SpqrInv (invertKEM pkIdx) := fun tr hinv =>
  step_invertKEM pkIdx hinv fun pk sk hbrok hnet _ hkem => by
    have hpub_pk := hinv.netPub pk hnet.baseAttackerKnows
    rw [kemPkInvert_eq_some hkem] at hpub_pk
    refine append_net_of_pub hinv ((Pub.inv_kemPk hinv hpub_pk).elim (fun hcls => ?_) id)
    have ⟨t, hrnd⟩ : ∃ t, sk = rnd t 64 := let ⟨_, t, h, _⟩ := hcls; ⟨t, h⟩
    rw [hrnd]
    exact .rand (.inr (.inr (.inr (.inr (.inr (.inl ⟨hrnd ▸ hcls, eventLogged_of_brokenKEMB hbrok⟩))))))

/-! ## `aliceStart` Transition -/

theorem preserves_aliceStart (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles) :
    Preserves SpqrInv (aliceStart a b idStateIdx regIdxB bh) := fun tr hinv =>
  step_aliceStart a b idStateIdx regIdxB bh hinv (append_rnd hinv 32)
    fun ikA ikBPk vkBPk spkPk spkSig pqPk pqSig opk honest hstA hregB
      _ hspkSig _ hpqSig hv1 hv2 _ _ _ => by
    have hikA := hinv.stOK a { kind := .identity, sk := ikA } idStateIdx hstA
    have hbundle := bundleOK_of_verify hinv hregB hspkSig.attackerKnows hpqSig.attackerKnows
      hv1 hv2 (i := tr.length + 5) (by omega)
    let hs := aliceOut tr ikA ikBPk spkPk pqPk opk
    let tr1 := tr.append (RndE 32); let tr2 := tr1.append (RndE 32)
    let dhsA := rnd tr2.length 32
    let stA := aliceInitSt b hs dhsA
    let tr3 := tr2.append (RndE 32); let tr4 := tr3.append (NetE hs.ek)
    let tr5 := tr4.append (NetE hs.ct)
    let tr6 := tr5.append (EvE (.AliceDone a b hs.ikA hs.ikB hs.spk hs.pqpk hs.opk hs.ek hs.ct hs.keys))
    let tr7 := tr6.append (TREvE (.InitSession a b (dhPk dhsA) hs.spk))
    let tr8 := tr7.append (CEvE (.HandshakeSession (stA.sessionInfo a) tr5.length))
    change SpqrInv (tr8.append (TRStE a stA))
    have hlen1 : tr1.length = tr.length + 1 := append_len tr _
    have hlen2 : tr2.length = tr.length + 2 := by rw [append_len tr1, hlen1]
    have hlen3 : tr3.length = tr.length + 3 := by rw [append_len tr2, hlen2]
    have hlen4 : tr4.length = tr.length + 4 := by rw [append_len tr3, hlen3]
    have hlen5 : tr5.length = tr.length + 5 := by rw [append_len tr4, hlen4]
    have had5 : tr6.EventLoggedAt
        (PQXDHEvent.AliceDone a b hs.ikA hs.ikB hs.spk hs.pqpk hs.opk hs.ek hs.ct hs.keys) (tr.length + 5) :=
      hlen5 ▸ CompTrace.eventLoggedAt_here tr5 _
    have hslot6 : AliceSlot tr6 tr.length :=
      ⟨(randAt_here tr 32).mono (by dy_le), hlen1 ▸ (randAt_here tr1 32).mono (by dy_le),
       hlen2 ▸ (randAt_here tr2 32).mono (by dy_le),
       a, b, hs.ikA, hs.ikB, hs.spk, hs.pqpk, hs.opk, hs.ek, hs.ct, hs.keys,
       hlen3 ▸ NetAt.mono (by dy_le) (Trace.at?_append tr3 (NetE hs.ek)),
       hlen4 ▸ NetAt.mono (by dy_le) (Trace.at?_append tr4 (NetE hs.ct)), had5⟩
    have hstA_ok8 : TRStateOK tr8 a stA :=
      ⟨tr5.length, hs.keys, by simp only [tr8, tr7, tr6, append_len]; omega,
       ⟨a, b, hs.ikA, hs.ikB, hs.spk, hs.pqpk, hs.opk,
        .inl ⟨hs.ek, hs.ct, hlen5.symm ▸ evAt_mono (by dy_le) had5⟩⟩,
       ⟨tr7.length, CompTrace.eventLoggedAt_here tr7 _⟩,
       .inl ⟨tr.length, congrArg (rnd · 32) hlen2, hslot6.mono (by dy_le)⟩,
       .init (.literal _), ⟨_, _, _, rfl⟩, ⟨_, _, _, 0, .inl rfl, rfl⟩,
       fun _ hc => by simp only [stA, List.mem_singleton] at hc; subst hc; exact .inl ⟨rfl, rfl, rfl⟩⟩
    have hpeel_ev : ∀ {ev : PQXDHEvent} {i}, tr5.EventLoggedAt ev i → tr.EventLoggedAt ev i :=
      fun h => eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other
        (eventLoggedAt_append_other (eventLoggedAt_append_other h rfl) rfl) rfl) rfl) rfl
    have hinv6 : SpqrInv tr6 := hinv.of_le (by dy_le)
      (fun x hx => by
        rcases (baseAttackerKnows_append_net tr4 hs.ct x).mp
            ((baseAttackerKnows_append_ev tr5 _ x).mp hx) with rfl | hx4
        · exact .inr (.encap pqPk (rnd (tr.length + 1) 32))
        · rcases (baseAttackerKnows_append_net tr3 hs.ek x).mp hx4 with rfl | hx3
          · exact .inr (.dhPub (.inr (.inr (.inr (.inl ⟨tr.length, rfl, hslot6⟩)))))
          · exact .inl ((baseAttackerKnows_append_rnd tr 32 x).mp
              ((baseAttackerKnows_append_rnd tr1 32 x).mp
                ((baseAttackerKnows_append_rnd tr2 32 x).mp hx3))))
      (fun _ _ _ h => .inl (CompTrace.pqxdhStoredAt_append_other rfl
        (CompTrace.pqxdhStoredAt_append_other rfl (CompTrace.pqxdhStoredAt_append_other rfl
          (CompTrace.pqxdhStoredAt_append_other rfl (CompTrace.pqxdhStoredAt_append_other rfl
            (CompTrace.pqxdhStoredAt_append_other rfl h)))))))
      (fun _ _ _ h => .inl (trStoredAt_append_other (trStoredAt_append_other (trStoredAt_append_other
        (trStoredAt_append_other (trStoredAt_append_other (trStoredAt_append_other h rfl) rfl)
          rfl) rfl) rfl) rfl))
      (fun _ _ _ _ _ _ _ h => .inl (eventLoggedAt_append_other (eventLoggedAt_append_other
        (eventLoggedAt_append_other (eventLoggedAt_append_other (eventLoggedAt_append_other
          (eventLoggedAt_append_other h rfl) rfl) rfl) rfl) rfl) rfl))
      (fun _ _ _ _ h => (eventLoggedAt_append_ev_iff.mp h).elim
        (fun ⟨_, h5⟩ => .inl (hpeel_ev h5)) (fun ⟨_, hE⟩ => by cases hE))
      (fun _ _ _ _ h => (eventLoggedAt_append_ev_iff.mp h).elim
        (fun ⟨_, h5⟩ => .inl (hpeel_ev h5)) (fun ⟨_, hE⟩ => by cases hE))
      (fun _ _ _ _ _ _ _ _ _ _ _ h => (eventLoggedAt_append_ev_iff.mp h).elim
        (fun ⟨_, h5⟩ => .inl (hpeel_ev h5))
        (fun ⟨hi, hE⟩ => by
          cases hE; exact hi ▸ .inr (hlen5.symm ▸
            ⟨tr.length, ikA, rfl, hslot6, hikA.mono (by dy_le), rfl, rfl,
              Prod.ext rfl rfl, hbundle.mono (by dy_le)⟩)))
      (fun _ _ _ _ _ _ _ _ _ _ _ h => (eventLoggedAt_append_ev_iff.mp h).elim
        (fun ⟨_, h5⟩ => .inl (hpeel_ev h5)) (fun ⟨_, hE⟩ => by cases hE))
      ((((((hinv.opkOrder.append_other rfl).append_other rfl).append_other rfl).append_other
        rfl).append_other rfl).append_ev
        (fun _ _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h))
    exact ((hinv6.append_trEv (fun _ _ _ _ _ _ h => by cases h)).append_cEv _).append_trSt hstA_ok8

end Symbolic.Swarm.COMPOSED.CompInv
