/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompInvDefs
public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Trace.Basic
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompRatchet
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.CREF.Prelude

/-!
# Responder Session Identifier Freshness

Proves `bobStart_sid_fresh_of_link`: if a fresh `bobHandshake` output has base key
`o.ek ∉ bobDoneBaseKeys T`, then no prior receiver event or stored `TRState` on a reachable
trace `T` shares the responder session identifier `concat (normalizeX25519Key rkey) o.keys.rk`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR

open DY.Libsignal.Composed.Refinement (bobDoneBaseKeys)

cref_open
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys pqxdhKdf pqxdhIkm agree isCanonicalKey)
open Symbolic.Swarm.COMPOSED.CompTermAlgebra (dhPk_inj dh_eq_dh_dhPk_cases dh_eq_of_sk_ne
  pqxdhKdf_rk_inj pqxdhIkm_inj_parts x25519Key_of_isCanonicalKey)
open Symbolic.Swarm.COMPOSED.CompInv (BobDoneFacts IKAt SPKAt RandAt rnd_inj)
open Symbolic.Swarm.COMPOSED.CompTrace (bind_bobHandshake_at run_bind_snd getLocalState_tr_fst
  RndE TRStEntry)
open DY.Libsignal.TripleRatchet (SessionInfo TRState TREvent)

private theorem dh_pk_inj_of_sk {pk₁ pk₂ sk : Bytes} (h : dh pk₁ sk = dh pk₂ sk) : pk₁ = pk₂ := by
  have hp2 := Bytes.pack_view? DiffieHellman.DhPk.SubF pk₂
  rcases h2 : pk₂.view? DiffieHellman.DhPk.SubF with _ | ⟨⟨a⟩⟩
  · have hp1 := Bytes.pack_view? DiffieHellman.DhPk.SubF pk₁
    rcases h1 : pk₁.view? DiffieHellman.DhPk.SubF with _ | ⟨⟨b⟩⟩
    · have hv := congrArg (fun x : Bytes => x.view? DiffieHellman.Dh.SubF) h
      dsimp only [dh, CanDH.dh] at hv; rw [h1, h2] at hv
      simp only [BytesView.view_pack, Option.some.injEq, DiffieHellman.Dh.SubF.mk.injEq] at hv
      exact hv.1
    · rw [h1] at hp1; have : pk₁ = dhPk b := hp1.symm; subst this
      rcases dh_eq_dh_dhPk_cases h.symm with ⟨hpk, _⟩ | ⟨hpk, _⟩ <;>
      · rw [hpk] at h2; simp only [dhPk, CanDH.dhPk, BytesView.view_pack] at h2; cases h2
  · rw [h2] at hp2; have : pk₂ = dhPk a := hp2.symm; subst this
    rcases dh_eq_dh_dhPk_cases h with ⟨hpk, _⟩ | ⟨hpk, rfl⟩ <;> exact hpk

private theorem ek_eq_of_dh2_dh3 {ek₁ ek₂ sB₁ sB₂ sS₁ sS₂ : Bytes} (hBS : sB₁ ≠ sS₁)
    (h2 : dh ek₁ sB₁ = dh ek₂ sB₂) (h3 : dh ek₁ sS₁ = dh ek₂ sS₂) : ek₁ = ek₂ := by
  by_cases hB : sB₁ = sB₂
  · subst hB; exact dh_pk_inj_of_sk h2
  · obtain ⟨he₁, he₂⟩ := dh_eq_of_sk_ne hB h2; rw [he₁, he₂] at h3
    rcases dh_eq_dh_dhPk_cases h3 with ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd (dhPk_inj h).symm hB
    · exact absurd h.symm hBS

private theorem ikAt_spkAt_ne {T : ExecTrace} {b : Participant} {sB sS : Bytes}
    (hI : IKAt T b sB) (hS : SPKAt T b sS) : sB ≠ sS := by
  rintro rfl
  obtain ⟨t, rfl, -, hev⟩ := hI
  obtain ⟨t', ht', -, hr, -⟩ := hS
  obtain ⟨rfl, -⟩ := rnd_inj ht'
  unfold RandAt at hr; simp only [DY.Trace.EventLoggedAt_eq_1] at hev
  rw [Trace.at?_eq_some] at hr hev
  obtain ⟨_, hr⟩ := hr; obtain ⟨_, hev⟩ := hev; rw [hr] at hev; cases hev

theorem bobHandshake_run_snd (b a : Participant) (kh : PQXDH.BobKeyHandles)
    (regIdxA ekIdx ctIdx : Nat) (tr : ExecTrace) :
    ((PQXDH.bobHandshake b a kh regIdxA ekIdx ctIdx).run tr).2.val = tr := by
  have hpure : (((PQXDH.bobHandshake b a kh regIdxA ekIdx ctIdx >>=
      fun _ => (pure () : Traceful Unit))).run tr).2.val =
      ((PQXDH.bobHandshake b a kh regIdxA ekIdx ctIdx).run tr).2.val := by
    rw [Traceful.run_bind]
    rcases (PQXDH.bobHandshake b a kh regIdxA ekIdx ctIdx).run tr with ⟨_ | _, _⟩ <;>
      simp only [Traceful.run_pure]
  rw [← hpure]
  exact bind_bobHandshake_at (Inv := (· = tr)) b a kh regIdxA ekIdx ctIdx tr rfl
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp only [Traceful.run_pure]

private theorem bobHandshake_run_keys {T : ExecTrace} {b a : Participant} {kh : PQXDH.BobKeyHandles}
    {regIdxA ekIdx ctIdx : Nat} {o : PQXDH.BobHandshakeOut}
    (ho : ((PQXDH.bobHandshake b a kh regIdxA ekIdx ctIdx).run T).1 = some o) :
    isCanonicalKey o.ek = true ∧ ∃ (sB sS dh1 ss : Bytes) (dh4 : Option Bytes),
      o.keys = pqxdhKdf (pqxdhIkm dh1 (agree o.ek sB) (agree o.ek sS) dh4 ss) := by
  classical
  let Goal : Prop := isCanonicalKey o.ek = true ∧ ∃ (sB sS dh1 ss : Bytes) (dh4 : Option Bytes),
      o.keys = pqxdhKdf (pqxdhIkm dh1 (agree o.ek sB) (agree o.ek sS) dh4 ss)
  let Inv (t : ExecTrace) : Prop := t = T ∨ Goal
  let f (o' : PQXDH.BobHandshakeOut) : Traceful Unit :=
    if o' = o then Random.genRand 32 >>= fun _ => pure () else pure ()
  have hstep : Inv (((PQXDH.bobHandshake b a kh regIdxA ekIdx ctIdx >>= f).run T).2.val) := by
    refine bind_bobHandshake_at (Inv := Inv) b a kh regIdxA ekIdx ctIdx T (Or.inl rfl)
      fun ikB spkSk pqsk opkSk ikA _ ek ct _ keys _ _ _ _ _ _ _ hcan hagree => ?_
    dsimp only [f]; split
    · next heq =>
      subst heq
      exact Or.inr ⟨hcan, ikB, spkSk, agree ikA spkSk,
        (PQXDH.errToOption (PQKem.kemDecap pqsk ct)).getD (PQKem.kemRejKey pqsk ct),
        opkSk.map (agree ek ·), (Option.some.inj hagree).symm⟩
    · exact Or.inl (by simp only [Traceful.run_pure])
  rw [run_bind_snd, ho, bobHandshake_run_snd] at hstep
  dsimp only [f] at hstep
  rw [ite_eq_left_iff.mpr fun h => absurd rfl h,
    Symbolic.Swarm.COMPOSED.CompTrace.run_genRand_bind_snd, Traceful.run_pure] at hstep
  rcases hstep with heq | hgoal
  · have hlen := congrArg Trace.length heq
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hlen
  · exact hgoal

/-- A logged `BobDone` event and a fresh `bobHandshake` output with equal root key `rk` have
equal base keys. -/
theorem bobDone_ek_eq_of_rk_eq_out {T : ExecTrace} {b a₁ : Participant}
    {ikB₁ ikA₁ spk₁ pq₁ ek₁ ct₁ ek₂ sB₂ sS₂ dh1₂ ss₂ : Bytes} {opk₁ dh4₂ : Option Bytes}
    {keys₁ keys₂ : HandshakeKeys} {i₁ : Nat} (h₁ : BobDoneFacts T b a₁ ikB₁ ikA₁ spk₁ pq₁ opk₁ ek₁ ct₁ keys₁ i₁)
    (hc₂ : isCanonicalKey ek₂ = true)
    (hk₂ : keys₂ = pqxdhKdf (pqxdhIkm dh1₂ (agree ek₂ sB₂) (agree ek₂ sS₂) dh4₂ ss₂))
    (hrk : keys₁.rk = keys₂.rk) : ek₁ = ek₂ := by
  obtain ⟨sB₁, sS₁, _, _, _, hI₁, -, hS₁, -, -, -, -, -, hc₁, -, hk₁, -, -⟩ := h₁
  rw [hk₁, hk₂] at hrk
  obtain ⟨-, h2, h3, -⟩ := pqxdhIkm_inj_parts (pqxdhKdf_rk_inj hrk)
  unfold agree at h2 h3
  rw [x25519Key_of_isCanonicalKey hc₁, x25519Key_of_isCanonicalKey hc₂] at h2 h3
  exact ek_eq_of_dh2_dh3 (ikAt_spkAt_ne hI₁ hS₁) h2 h3

/-- Every responder `HandshakeSession s d` on `tr` corresponds to a `BobDone` event at `d`
whose root key `keys.rk` is the second component of `s.sid`. -/
@[expose] def BobSidLink (tr : ExecTrace) : Prop :=
  ∀ (s : SessionInfo) (d : Nat), tr.EventLogged (ComposedEvent.HandshakeSession s d) →
    s.initiator = false → ∃ (pk : Bytes) (a : Participant) (ikB ikA spk pqpk ek ct : Bytes)
      (opk : Option Bytes) (keys : HandshakeKeys),
      tr.EventLoggedAt (PQXDHEvent.BobDone s.me a ikB ikA spk pqpk opk ek ct keys) d ∧
      s.sid = DY.Concat.concat (X25519.normalizeX25519Key pk) keys.rk

theorem concat_inj_parts {a₁ b₁ a₂ b₂ : Bytes}
    (h : DY.Concat.concat a₁ b₁ = DY.Concat.concat a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 := congrArg (fun x => x.view? DY.Concat.Concat.SubF) h
  simp only [DY.Concat.concat, DY.Concat.CanConcat.concat, BytesView.view_pack,
    Option.some.injEq, DY.Concat.Concat.SubF.mk.injEq] at h1
  exact h1

/-- Session-identifier freshness for `bobStart` from `BobSidLink` and `o.ek ∉ bobDoneBaseKeys T`. -/
theorem bobStart_sid_fresh_of_link {T : ExecTrace}
    (hreach : T.Reachable DY.Libsignal.Composed.reachability) (hlink : BobSidLink T)
    {b a : Participant} {kh : PQXDH.BobKeyHandles} {regIdxA ekIdx ctIdx : Nat}
    {o : PQXDH.BobHandshakeOut} (ho : ((PQXDH.bobHandshake b a kh regIdxA ekIdx ctIdx).run T).1 = some o)
    (hek : o.ek ∉ bobDoneBaseKeys T) (rkey : Bytes) :
    let s : SessionInfo := ⟨DY.Concat.concat (X25519.normalizeX25519Key rkey) o.keys.rk, false, b, a⟩
    ((∀ seed pqSalt n r pIdx i, ¬ T.EventLoggedAt (TREvent.MessageKey s .receiver seed pqSalt n r pIdx) i) ∧
      (∀ pk n seed r srcIdx i, ¬ T.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed r srcIdx) i)) ∧
    (∀ q j st, ((PersistentLocalState.getLocalState q j : Traceful TRState).run T).1 = some st →
      st.sessionInfo q ≠ s) := by
  intro s
  have hno : ∀ d, ¬ T.EventLogged (ComposedEvent.HandshakeSession s d) := fun d hhs => by
    obtain ⟨_, _, _, _, _, _, ek, _, _, keys, hbd, hsid⟩ := hlink _ d hhs rfl
    obtain ⟨hcan, _, _, _, _, _, hk⟩ := bobHandshake_run_keys ho
    have hfacts := (Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable _ hreach).bobDone
      _ _ _ _ _ _ _ _ _ _ _ hbd
    have hek' : ek = o.ek := bobDone_ek_eq_of_rk_eq_out hfacts hcan hk (concat_inj_parts hsid).2.symm
    refine hek (hek' ▸ ?_)
    simp only [bobDoneBaseKeys, List.mem_filterMap, List.mem_range]
    have hlt : d < T.length := Trace.EventLoggedAt_implies_i_le_length _ d T hbd
    refine ⟨d, hlt, ?_⟩
    simp only [DY.Trace.getEventAt_eq_1]
    simp only [DY.Trace.EventLoggedAt_eq_1] at hbd
    rw [hbd]
  have horig := Symbolic.Swarm.COMPOSED.CompRatchet.compSessionOriginInv_reachable hreach
  refine ⟨⟨fun _ _ _ _ _ i hev => let ⟨d, _, hhs, _⟩ := horig.mkSession _ _ _ _ _ _ _ ⟨i, hev⟩; hno d hhs,
      fun _ _ _ _ _ i hev => let ⟨_, d, _, hhs, _⟩ := horig.skippedOK _ _ _ _ _ _ ⟨i, hev⟩; hno d hhs⟩,
    fun q j st hst hs => ?_⟩
  rw [getLocalState_tr_fst] at hst
  rcases hat : (T.at? j : Option TRStEntry) with _ | ⟨⟨p, st'⟩⟩
  · rw [hat] at hst; cases hst
  · rw [hat] at hst; dsimp only at hst
    split at hst
    · next hp =>
      subst hp; cases hst
      obtain ⟨-, -, ⟨d, _, hhs, _⟩, -⟩ := horig.storedOK p st j hat
      exact hno d (hs ▸ hhs)
    · cases hst

end Symbolic.Swarm.CREF.TR
