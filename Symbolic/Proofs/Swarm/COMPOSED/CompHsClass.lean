/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.Trace.Basic
import DY.Actions.ProtocolEvent
public import Symbolic.Proofs.Swarm.COMPOSED.CompInvDefs
import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# Prekey Class Secrecy, Coin Unobservability, and Handshake Compromise Bridge

Proves prekey owner uniqueness (`SPKAt.owner_unique`, `PQAt.owner_unique`, `OPKAt.owner_unique`),
class secrecy under `SpqrInv` (`pub_SPK`, `pub_PQ`, `pub_OPK`, `pub_EK`), Diffie-Hellman inversion
in `Pub` (`pub_agree_dhPk`), unobservability of Alice's KEM coins (`not_pub_coins`), and the
shared parametric Alice/Bob handshake-compromise bridges (`aliceHandshakeWasCompromised_of_closed`,
`bobHandshakeWasCompromised_of_closed`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.COMPOSED.CompInv

open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.PQKem DY.Signature DY.X25519
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH hiding x25519LowOrder
open DY.Libsignal.Composed
open Symbolic.Swarm.COMPOSED.CompTermAlgebra
open Symbolic.Swarm.COMPOSED.CompKeyInversion
open Symbolic.Swarm.COMPOSED.CompInv.CompPubInv

/-! ## Trace-entry Exclusivity and Prekey Owner Uniqueness -/

namespace HsClassHelpers

theorem proj_inj {E : Type} [ExecTraceTypes.Has E] (e : E) :
    (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = some e :=
  BundleVerifyHelpers.proj_inj e

theorem evAt_unique {tr : ExecTrace} {ev ev' : PQXDHEvent} {i : Nat}
    (h : tr.EventLoggedAt ev i) (h' : tr.EventLoggedAt ev' i) : ev = ev' :=
  BundleVerifyHelpers.evAt_unique h h'

theorem randAt_unique {tr : ExecTrace} {t n n' : Nat} (h : RandAt tr t n)
    (h' : RandAt tr t n') : n = n' := by
  unfold RandAt at h h'; rw [h] at h'; cases h'; rfl

theorem randAt_not_evAt {tr : ExecTrace} {t n : Nat} {ev : PQXDHEvent} (h : RandAt tr t n)
    (h' : tr.EventLoggedAt ev t) : False := BundleVerifyHelpers.randAt_not_evAt h h'

theorem randAt_not_netAt {tr : ExecTrace} {t n : Nat} {msg : Bytes}
    (h : RandAt tr t n) (h' : NetAt tr msg t) : False :=
  BundleVerifyHelpers.at?_disjoint h h' rfl

private theorem randAt_succ_contra {tr : ExecTrace} {t sz : Nat} (hr : RandAt tr (t + 1) sz) :
    (∀ p, ¬ IKAt tr p (rnd t 32)) ∧ (∀ b, ¬ OPKAt tr b (rnd t 32)) ∧
    ¬ RatchetAt tr (rnd t 32) ∧ ¬ TRRatchetAt tr (rnd t 32) ∧
    (∀ t' n msg, rnd t 32 = rnd (t' + 1) n → NetAt tr msg (t' + 2) → False) := by
  refine ⟨fun _ ⟨_, ht, _, he⟩ => ?_, fun _ ⟨_, ht, _, he⟩ => ?_,
    fun ⟨t', ht, _, _, _, _, _, _, _, _, _, _, _, _, _, hn, _, _⟩ => ?_,
    fun ⟨_, _, ht, _, hn⟩ => ?_, fun t' _ _ ht hn => ?_⟩
  · cases (rnd_inj ht).1; exact randAt_not_evAt hr he
  · cases (rnd_inj ht).1; exact randAt_not_evAt hr he
  · have h1 := (rnd_inj ht).1
    exact randAt_not_netAt hr (by rw [show t' + 3 = t + 1 by omega] at hn; exact hn)
  · cases (rnd_inj ht).1; exact randAt_not_netAt hr hn
  · have h1 := (rnd_inj ht).1
    exact randAt_not_netAt hr (by rw [show t' + 2 = t + 1 by omega] at hn; exact hn)

end HsClassHelpers

open HsClassHelpers

theorem SPKAt.owner_unique {tr : ExecTrace} {b b' : Participant} {r : Bytes}
    (h : SPKAt tr b r) (h' : SPKAt tr b' r) : b = b' := by
  obtain ⟨_, hr, _, _, he⟩ := h; obtain ⟨_, hr', _, _, he'⟩ := h'
  obtain rfl := (rnd_inj (hr.symm.trans hr')).1; cases evAt_unique he he'; rfl

theorem PQAt.owner_unique {tr : ExecTrace} {b b' : Participant} {r : Bytes}
    (h : PQAt tr b r) (h' : PQAt tr b' r) : b = b' := by
  obtain ⟨_, hr, _, _, he⟩ := h; obtain ⟨_, hr', _, _, he'⟩ := h'
  obtain rfl := (rnd_inj (hr.symm.trans hr')).1; cases evAt_unique he he'; rfl

theorem OPKAt.owner_unique {tr : ExecTrace} {b b' : Participant} {r : Bytes}
    (h : OPKAt tr b r) (h' : OPKAt tr b' r) : b = b' := by
  obtain ⟨_, hr, _, he⟩ := h; obtain ⟨_, hr', _, he'⟩ := h'
  obtain rfl := (rnd_inj (hr.symm.trans hr')).1; cases evAt_unique he he'; rfl

/-! ## Prekey Class Secrecy, `pub_agree_dhPk`, and Coin Unobservability -/

theorem pub_SPK {tr : ExecTrace} (hinv : SpqrInv tr) {b : Participant} {r : Bytes}
    (hspk : SPKAt tr b r) (hpub : Pub tr r) :
    tr.EventLogged (PQXDHEvent.CompromisedSPK b (dhPk r)) ∨
    (∃ j, tr.EventLoggedAt PQXDHEvent.BrokenDH j) := by
  have hs₀ := hspk; obtain ⟨t, rfl, _, hr64, hev⟩ := hspk
  obtain ⟨hnoIK, hnoOPK, hnoRat, hnoTR, hnoMsg2⟩ := randAt_succ_contra hr64
  rcases Pub.inv_rand hinv hpub with
    ⟨_, hik, _⟩ | ⟨_, hspk', he⟩ | ⟨_, hpq, _⟩ | ⟨_, hopk, _⟩ |
    ⟨_, hbdh⟩ | ⟨⟨_, hpq⟩, _⟩ | ⟨hrat | htr, _⟩ | hmsg
  · exact (hnoIK _ hik).elim
  · cases SPKAt.owner_unique hs₀ hspk'; exact .inl he
  · exact (BundleVerifyHelpers.pqAt_ne_rnd32 hpq).elim
  · exact (hnoOPK _ hopk).elim
  · exact .inr hbdh
  · exact (BundleVerifyHelpers.pqAt_ne_rnd32 hpq).elim
  · exact (hnoRat hrat).elim
  · exact (hnoTR htr).elim
  · rcases hmsg with ⟨_, _, _, ht, _, _, hn2, _⟩ | ⟨_, _, _, ht, _, _, hn2, _⟩
    · cases (rnd_inj ht).1; exact (BundleVerifyHelpers.netAt_not_evAt hn2 hev).elim
    · exact (hnoMsg2 _ _ _ ht hn2).elim

theorem pub_PQ {tr : ExecTrace} (hinv : SpqrInv tr) {b : Participant} {r : Bytes}
    (hpq : PQAt tr b r) (hpub : Pub tr r) :
    tr.EventLogged (PQXDHEvent.CompromisedPQSPK b (kemPk r)) ∨
    tr.EventLogged PQXDHEvent.BrokenKEM := by
  have hq₀ := hpq; obtain ⟨t, rfl, _, hr64, _⟩ := hpq
  rcases Pub.inv_rand hinv hpub with
    ⟨_, ⟨_, ht, _⟩, _⟩ | ⟨_, ⟨_, ht, _⟩, _⟩ | ⟨_, hpq', he⟩ | ⟨_, ⟨_, ht, _⟩, _⟩ |
    ⟨hdh, _⟩ | ⟨_, hbkem⟩ | ⟨hrat, _⟩ | hmsg
  · have := (rnd_inj ht).2; omega
  · have := (rnd_inj ht).2; omega
  · cases PQAt.owner_unique hq₀ hpq'; exact .inl he
  · have := (rnd_inj ht).2; omega
  · rcases hdh with ⟨_, _, ht, _⟩ | ⟨_, _, ht, _⟩ | ⟨_, _, ht, _⟩ |
      ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, _, ht, _⟩ <;> (have := (rnd_inj ht).2; omega)
  · exact .inr hbkem
  · rcases hrat with ⟨_, ht, _⟩ | ⟨_, _, ht, _⟩ <;> (have := (rnd_inj ht).2; omega)
  · rcases hmsg with ⟨_, _, _, ht, _⟩ | ⟨t', _, _, ht', _, _, hn2, _⟩
    · have := (rnd_inj ht).2; omega
    · have h1 := (rnd_inj ht').1
      exact (randAt_not_netAt hr64 (by rw [show t' + 2 = t + 1 by omega] at hn2; exact hn2)).elim

theorem pub_OPK {tr : ExecTrace} (hinv : SpqrInv tr) {b : Participant} {r : Bytes}
    (hopk : OPKAt tr b r) (hpub : Pub tr r) :
    tr.EventLogged (PQXDHEvent.CompromisedOPK b (dhPk r)) ∨
    tr.EventLogged PQXDHEvent.BrokenDH := by
  have ho₀ := hopk; obtain ⟨t, rfl, _, hev⟩ := hopk
  obtain ⟨hnoSPK, hnoRat, hnoTR, hnoMsg⟩ := BundleVerifyHelpers.evAt_succ_contra hev
  rcases Pub.inv_rand hinv hpub with
    ⟨_, ⟨_, ht, _, hev'⟩, _⟩ | ⟨_, hspk, _⟩ | ⟨_, hpq, _⟩ | ⟨_, hopk', he⟩ |
    ⟨_, hbdh⟩ | ⟨⟨_, hpq⟩, _⟩ | ⟨hrat | htr, _⟩ | hmsg
  · cases (rnd_inj ht).1; cases evAt_unique hev hev'
  · exact (hnoSPK _ hspk).elim
  · exact (BundleVerifyHelpers.pqAt_ne_rnd32 hpq).elim
  · cases OPKAt.owner_unique ho₀ hopk'; exact .inl he
  · exact .inr hbdh
  · exact (BundleVerifyHelpers.pqAt_ne_rnd32 hpq).elim
  · exact (hnoRat hrat).elim
  · exact (hnoTR htr).elim
  · exact (hnoMsg hmsg).elim

theorem pub_EK {tr : ExecTrace} (hinv : SpqrInv tr) {t : Nat}
    (h : AliceSlot tr t) (hpub : Pub tr (rnd t 32)) :
    ∃ j, tr.EventLoggedAt PQXDHEvent.BrokenDH j := by
  obtain ⟨_, hr1, hr2, _⟩ := h
  obtain ⟨hnoIK, hnoOPK, hnoRat, hnoTR, hnoMsg2⟩ := randAt_succ_contra hr1
  rcases Pub.inv_rand hinv hpub with
    ⟨_, hik, _⟩ | ⟨_, ⟨_, ht, _, hr64, _⟩, _⟩ | ⟨_, hpq, _⟩ | ⟨_, hopk, _⟩ |
    ⟨_, hbdh⟩ | ⟨⟨_, hpq⟩, _⟩ | ⟨hrat | htr, _⟩ | hmsg
  · exact (hnoIK _ hik).elim
  · cases (rnd_inj ht).1; have := randAt_unique hr1 hr64; omega
  · exact (BundleVerifyHelpers.pqAt_ne_rnd32 hpq).elim
  · exact (hnoOPK _ hopk).elim
  · exact hbdh
  · exact (BundleVerifyHelpers.pqAt_ne_rnd32 hpq).elim
  · exact (hnoRat hrat).elim
  · exact (hnoTR htr).elim
  · rcases hmsg with ⟨_, _, _, ht, _, _, hn2, _⟩ | ⟨_, _, _, ht, _, _, hn2, _⟩
    · cases (rnd_inj ht).1; exact (randAt_not_netAt hr2 hn2).elim
    · exact (hnoMsg2 _ _ _ ht hn2).elim

theorem pub_agree_dhPk {tr : ExecTrace} (hinv : SpqrInv tr) {s1 s2 : Bytes}
    (h : Pub tr (agree (dhPk s1) s2)) : Pub tr s1 ∨ Pub tr s2 := by
  unfold agree at h; rw [x25519Key_dhPk] at h
  dsimp only [DiffieHellman.dh, DiffieHellman.CanDH.dh, DiffieHellman.dhPk,
    DiffieHellman.CanDH.dhPk] at h
  simp only [BytesView.view_pack] at h
  split at h
  · exact (Pub.inv_dhPack hinv h).elim .inr fun ⟨_, heq, hs⟩ => .inl (dhPk_inj heq ▸ hs)
  · exact (Pub.inv_dhPack hinv h).elim .inl fun ⟨_, heq, hs⟩ => .inr (dhPk_inj heq ▸ hs)

theorem not_pub_coins_of_spqrInv {tr : ExecTrace} (hinv : SpqrInv tr) {t : Nat}
    (hs : AliceSlot tr t) : ¬ Pub tr (rnd (t + 1) 32) := by
  intro h
  obtain ⟨hnoIK, hnoOPK, hnoRat, hnoTR, hnoMsg2⟩ := randAt_succ_contra hs.2.2.1
  have hnoSPK : ∀ b, ¬ SPKAt tr b (rnd (t + 1) 32) := fun _ ⟨_, ht', _, hr64, _⟩ => by
    have : _ = t + 1 := (rnd_inj ht').1.symm; subst this
    have := randAt_unique hs.2.2.1 hr64; omega
  have hnoEK : ¬ EKAt tr (rnd (t + 1) 32) := fun ⟨t', ht', _, _, hr2', _⟩ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hn3, _, _⟩ := hs
    have h1 := (rnd_inj ht').1
    exact randAt_not_netAt (by rw [show t' + 2 = t + 3 by omega] at hr2'; exact hr2') hn3
  rcases Pub.inv_rand hinv h with
    ⟨_, hik, _⟩ | ⟨_, hspk, _⟩ | ⟨_, hpq, _⟩ | ⟨_, hopk, _⟩ |
    ⟨hdh, _⟩ | ⟨⟨_, hpq⟩, _⟩ | ⟨hrat | htr, _⟩ | hmsg
  · exact hnoIK _ hik
  · exact hnoSPK _ hspk
  · exact BundleVerifyHelpers.pqAt_ne_rnd32 hpq
  · exact hnoOPK _ hopk
  · rcases hdh with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | h | h
    · exact hnoIK _ h
    · exact hnoSPK _ h
    · exact hnoOPK _ h
    · exact hnoEK h
    · exact hnoRat h
    · exact hnoTR h
  · exact BundleVerifyHelpers.pqAt_ne_rnd32 hpq
  · exact hnoRat hrat
  · exact hnoTR htr
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hn4, _⟩ := hs
    rcases hmsg with ⟨t', _, _, ht', _, _, _, _, hev3⟩ | ⟨t', _, _, ht', _, _, hn2, _⟩
    · have h1 := (rnd_inj ht').1
      exact BundleVerifyHelpers.at?_disjoint hn4
        ((DY.Trace.EventLoggedAt_eq_1 _ _ _).mp (by rw [show t' + 3 = t + 4 by omega] at hev3; exact hev3)) rfl
    · exact hnoMsg2 t' _ _ ht' hn2

/-- Under `SpqrInv tr`, the KEM encapsulation coins `rnd (t + 1) 32` of an `AliceSlot` are never in
`Pub tr`. -/
abbrev not_pub_coins := @not_pub_coins_of_spqrInv

/-! ## Unified Alice and Bob Handshake Compromise Bridges -/

/-- Parametric initiator-secrecy / Alice handshake-compromise bridge shared by `CompInv` and
`CompFsTop`. -/
theorem aliceHandshakeWasCompromised_of_closed {tr : ExecTrace} (hinv : SpqrInv tr)
    {C : Bytes → Prop} {R : Prop}
    (hpub_rnd : ∀ {t sz}, C (rnd t sz) → Pub tr (rnd t sz))
    (hinv_ag : ∀ {s1 s2}, C (agree (dhPk s1) s2) → C s1 ∨ C s2)
    (hinv_ss : ∀ {pk e}, C (kemEncap pk e).2 → (C pk ∧ C e) ∨ (∃ sk, pk = kemPk sk ∧ C sk))
    {a b : Participant} {ikA ikB spk pqpk : Bytes} {opk : Option Bytes}
    {ek ct : Bytes} {keys : HandshakeKeys} {i : Nat}
    (hA : tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) i)
    (hikm : ∀ d1 d2 d3 d4 ss, keys = pqxdhKdf (pqxdhIkm d1 d2 d3 d4 ss) →
      (C d1 ∧ C d2 ∧ C d3 ∧ (∀ d, d4 = some d → C d) ∧ C ss) ∨ R) :
    AliceHandshakeWasCompromised b ikB spk pqpk i tr ∨ R := by
  have hpub_eq : ∀ {r sz} {P : Nat → Prop}, (∃ t, r = rnd t sz ∧ P t) → C r → Pub tr r :=
    fun ⟨_, h, _⟩ c => h ▸ hpub_rnd (h ▸ c)
  obtain ⟨t, sA, rfl, hslot, _, _, _, hagr, hbundle⟩ :=
    hinv.aliceDone _ _ _ _ _ _ _ _ _ _ _ hA
  rcases hbundle with ⟨sB, sS, sQ, hB, rfl, hS, rfl, hQ, rfl⟩ | ⟨j, hj, hlt⟩ | ⟨j, hj, hlt⟩
  · have hkeys : keys = pqxdhKdf (pqxdhIkm (agree (dhPk sS) sA) (agree (dhPk sB) (rnd t 32))
        (agree (dhPk sS) (rnd t 32)) (opk.map (agree · (rnd t 32)))
        (kemEncap (kemPk sQ) (rnd (t + 1) 32)).2) := by
      rcases hE : kemEncap (kemPk sQ) (rnd (t + 1) 32) with ⟨c, s⟩
      simp only [aliceAgreement, hE, Prod.mk.injEq] at hagr; exact hagr.2
    rcases hikm _ _ _ _ _ hkeys with ⟨_, hd2, hd3, _, hss⟩ | hr
    · have hPQ : tr.EventLogged (PQXDHEvent.CompromisedPQSPK b (kemPk sQ)) ∨
          tr.EventLogged PQXDHEvent.BrokenKEM :=
        (hinv_ss hss).elim (fun ⟨_, hc⟩ => absurd (hpub_rnd hc) (not_pub_coins hinv hslot))
          fun ⟨_, hsk, hpk⟩ => by obtain rfl := kemPk_inj hsk; exact pub_PQ hinv hQ (hpub_eq hQ hpk)
      rcases hinv_ag hd2 with h2 | h2
      · rcases pub_IK hinv hB (hpub_eq hB h2) with ⟨j, hj⟩ | ⟨j, hj⟩
        · rcases hinv_ag hd3 with h3 | h3
          · rcases pub_SPK hinv hS (hpub_eq hS h3) with hcs | ⟨j', hj'⟩
            · exact .inl (.inl ⟨j, hj, .inr ⟨hcs, hPQ⟩⟩)
            · exact .inl (.inr ⟨j', hj', .inr hPQ⟩)
          · obtain ⟨j', hj'⟩ := pub_EK hinv hslot (hpub_rnd h3); exact .inl (.inr ⟨j', hj', .inr hPQ⟩)
        · exact .inl (.inr ⟨j, hj, .inr hPQ⟩)
      · obtain ⟨j, hj⟩ := pub_EK hinv hslot (hpub_rnd h2); exact .inl (.inr ⟨j, hj, .inr hPQ⟩)
    · exact .inr hr
  · exact .inl (.inl ⟨j, hj, .inl hlt⟩)
  · exact .inl (.inr ⟨j, hj, .inl hlt⟩)

/-- Parametric responder-secrecy / Bob handshake-compromise bridge shared by `CompInv` and
`CompFsTop`. -/
theorem bobHandshakeWasCompromised_of_closed {tr : ExecTrace} (hinv : SpqrInv tr)
    {C : Bytes → Prop} {R : Prop}
    (hpub_rnd : ∀ {t sz}, C (rnd t sz) → Pub tr (rnd t sz))
    (hinv_ag : ∀ {s1 s2}, C (agree (dhPk s1) s2) → C s1 ∨ C s2)
    (hinv_ss : ∀ {pk e}, C (kemEncap pk e).2 → (C pk ∧ C e) ∨ (∃ sk, pk = kemPk sk ∧ C sk))
    {b a : Participant} {ikB ikA spk pqpk : Bytes} {opk : Option Bytes}
    {ek ct : Bytes} {keys : HandshakeKeys} {i : Nat}
    (hB : tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i)
    (hikm : ∀ d1 d2 d3 d4 ss, keys = pqxdhKdf (pqxdhIkm d1 d2 d3 d4 ss) →
      (C d1 ∧ C d2 ∧ C d3 ∧ (∀ d, d4 = some d → C d) ∧ C ss) ∨ R) :
    BobHandshakeWasCompromised b a ikB ikA spk pqpk opk i tr ∨ R := by
  have hpub_eq : ∀ {r sz} {P : Nat → Prop}, (∃ t, r = rnd t sz ∧ P t) → C r → Pub tr r :=
    fun ⟨_, h, _⟩ c => h ▸ hpub_rnd (h ▸ c)
  obtain ⟨sB, sS, sQ, o, ss, hsB, hikB, hsS, hspk, hsQ, hpqpk, ho, hopk, _, hdec, hkeys, _, hauth⟩ :=
    hinv.bobDone _ _ _ _ _ _ _ _ _ _ _ hB
  rcases hauth with ⟨j, a', b', spk', opk', _, hAlice⟩ | hCIK | hCSPK | hBDH
  · obtain ⟨t, sA, _, hSlot, _, _, hek_eq, hAliceAgree, _⟩ :=
      hinv.aliceDone _ _ _ _ _ _ _ _ _ _ _ hAlice
    have hct : ct = (kemEncap (kemPk sQ) (rnd (t + 1) 32)).1 := by
      simpa [aliceAgreement, hpqpk] using congrArg Prod.fst hAliceAgree
    have hss_eq : ss = (kemEncap (kemPk sQ) (rnd (t + 1) 32)).2 := by
      rw [hdec, hct, kemDecap_kemEncap sQ (rnd (t + 1) 32)]; rfl
    rcases hikm _ _ _ _ _ hkeys with ⟨_, hdh2, hdh3, hdh4, hssPub⟩ | hr
    · rw [hss_eq] at hssPub
      have hpqLeak : tr.EventLogged (PQXDHEvent.CompromisedPQSPK b pqpk) ∨
          tr.EventLogged PQXDHEvent.BrokenKEM :=
        hpqpk ▸ (hinv_ss hssPub).elim (fun ⟨_, hc⟩ => absurd (hpub_rnd hc) (not_pub_coins hinv hSlot))
          fun ⟨_, heq, hsk⟩ => by obtain rfl := kemPk_inj heq; exact pub_PQ hinv hsQ (hpub_eq hsQ hsk)
      by_cases hBDH : tr.EventLogged PQXDHEvent.BrokenDH
      · exact .inl (.inr (.inr ⟨hBDH, hpqLeak⟩))
      · have hnotEk : ¬ C (rnd t 32) := fun h => hBDH (pub_EK hinv hSlot (hpub_rnd h))
        rw [hek_eq] at hdh2 hdh3 hdh4
        have hikBComp := hikB ▸ (pub_IK hinv hsB (hpub_eq hsB ((hinv_ag hdh2).resolve_left hnotEk))).resolve_right hBDH
        have hspkComp := hspk ▸ (pub_SPK hinv hsS (hpub_eq hsS ((hinv_ag hdh3).resolve_left hnotEk))).resolve_right hBDH
        refine .inl (.inr (.inl ⟨hikBComp, hspkComp, ?_, hpqLeak⟩))
        cases o with
        | none => subst hopk; exact .inl rfl
        | some sO =>
          subst hopk
          have hsO := (hinv_ag (hdh4 _ rfl)).resolve_left hnotEk
          have hO := ho sO rfl
          exact .inr ⟨dhPk sO, rfl, hinv.compOpk_loggedBefore hB ((pub_OPK hinv hO (hpub_eq hO hsO)).resolve_right hBDH)⟩
    · exact .inr hr
  · exact .inl (.inl (.inl hCIK))
  · exact .inl (.inl (.inr (.inl hCSPK)))
  · exact .inl (.inl (.inr (.inr hBDH)))

end Symbolic.Swarm.COMPOSED.CompInv
