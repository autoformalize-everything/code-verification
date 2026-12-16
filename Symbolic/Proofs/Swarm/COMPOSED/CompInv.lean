/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompInvDefs
import Symbolic.Proofs.Swarm.COMPOSED.CompHsClass
import Symbolic.Proofs.Swarm.COMPOSED.CompPresBob
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace

/-!
# Composed Trace Invariant and PQXDH Security Theorems

Proves that `SpqrInv` holds on every reachable trace of `Composed.reachability`
(`spqrInv_of_reachable`) and derives initiator secrecy (`alice_initiator_secrecy`), responder
secrecy (`bob_responder_secrecy`), and handshake authentication (`authentication`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.COMPOSED.CompInv

open DY DY.DiffieHellman DY.X25519
open DY.Libsignal.PQXDH hiding x25519LowOrder
open DY.Libsignal.Composed
open Symbolic.Swarm.COMPOSED.CompTermAlgebra
open Symbolic.Swarm.COMPOSED.CompKeyInversion

/-- `SpqrInv` holds on every trace reachable under `Composed.reachability`. -/
theorem spqrInv_of_reachable (tr : ExecTrace)
    (hreach : tr.Reachable DY.Libsignal.Composed.reachability) : SpqrInv tr := by
  induction hreach with
  | Base => exact spqrInv_nil
  | Step input hPre hReachPre hInv =>
    rcases input with ⟨⟨i, hi⟩, inp⟩
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    · exact preserves_net inp _ hPre hInv
    · exact preserves_registerIdentity inp _ hInv
    · exact preserves_registerCorruptIdentity inp.1 inp.2 _ hInv
    · exact preserves_genSignedPrekey inp.1 inp.2 _ hInv
    · exact preserves_genPQPrekey inp.1 inp.2 _ hInv
    · exact preserves_genOneTimePrekey inp _ hInv
    · exact preserves_aliceStart inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 _ hInv
    · exact preserves_bobStart inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2.1 inp.2.2.2.2.2.1 inp.2.2.2.2.2.2 _ hInv (cikOK_of_reachable hReachPre hInv)
    · exact preserves_messageEncrypt inp.1 inp.2.1 inp.2.2.1 inp.2.2.2 _ hInv
    · exact preserves_messageEncryptAbort inp.1 inp.2 _ hInv
    · exact preserves_messageDecrypt inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 _ hInv
    · exact preserves_messageDecryptSkipped inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2.1 inp.2.2.2.2.2 _ hInv
    · exact preserves_exposeKey inp.1 inp.2.1 inp.2.2 _ hInv
    · exact preserves_exposeSpqr inp.1 inp.2 _ hInv
    · exact preserves_exposeSkipped inp _ hInv
    · exact preserves_compromiseIK inp.1 inp.2 _ hInv
    · exact preserves_compromiseSPK inp.1 inp.2 _ hInv
    · exact preserves_compromisePQSPK inp.1 inp.2 _ hInv
    · exact preserves_compromiseOPK inp.1 inp.2 _ hInv
    · exact preserves_breakDH _ hInv
    · exact preserves_breakKEM _ hInv
    · exact preserves_invertDH inp _ hInv
    · exact preserves_invertKEM inp _ hInv
    · omega

theorem responderSecrecyQuery_of_spqrInv {tr : ExecTrace} (hinv : SpqrInv tr) :
    DY.Libsignal.PQXDH.AliceInitiatorSecrecyQuery tr (fun t => t.AttackerKnows tr) :=
  fun _ _ _ _ _ _ _ _ _ _ _ hA _ hblk hkk =>
    aliceHandshakeWasCompromised_of_closed hinv (C := Pub tr) id (pub_agree_dhPk hinv)
      (Pub.inv_ss hinv) hA fun _ _ _ _ _ hkeys =>
        pub_handshakeBlock_inv hinv hkeys hblk (pub_of_knows hinv hkk)

theorem initiatorSecrecyQuery_of_spqrInv {tr : ExecTrace} (hinv : SpqrInv tr) :
    DY.Libsignal.PQXDH.BobResponderSecrecyQuery tr (fun t => t.AttackerKnows tr) :=
  fun _ _ _ _ _ _ _ _ _ _ _ hB _ hblk hkk =>
    bobHandshakeWasCompromised_of_closed hinv (C := Pub tr) id (pub_agree_dhPk hinv)
      (Pub.inv_ss hinv) hB fun _ _ _ _ _ hkeys =>
        pub_handshakeBlock_inv hinv hkeys hblk (pub_of_knows hinv hkk)

theorem authenticationQuery_of_spqrInv {tr : ExecTrace} (hinv : SpqrInv tr) :
    AuthenticationQuery tr := by
  intro b a ikB ikA spk pqpk opk ek ct keys i hBob
  obtain ⟨sB, sS, sQ, o, e, _, rfl, _, rfl, _, rfl, _, rfl, _, hdec, hkeys,
    ⟨r, vkA, hon, hr_lt, hreg⟩, hor⟩ := hinv.bobDone _ _ _ _ _ _ _ _ _ _ _ hBob
  rcases hor with ⟨j, a', b', spk', opk', hj, hAlice⟩ | hcik | hcspk | hbdh
  · obtain ⟨t, sA, rfl, _, hA, hikA, _, hAliceAgree, _⟩ :=
      hinv.aliceDone _ _ _ _ _ _ _ _ _ _ _ hAlice
    have hbob7 : bobAgreement sB sS sQ o ikA ek ct = some keys := by
      rw [bobAgreement_eq_some_iff, ← hdec]; exact hkeys
    obtain ⟨hdh1, _, hdh3, hdh4, _, _, _⟩ :=
      bobAgreement_rk_eq_aliceAgreement_rk hbob7 (congrArg (fun p => p.2.rk) hAliceAgree)
    have hSameSpk := sameDHKey_of_agree_eq_uncond (hikA ▸ hdh1)
    have hSameEk := sameDHKey_of_agree_right_eq
      (show agree ek sS = agree (dhPk (rnd t 32)) sS by
        rw [hdh3, ← agree_of_sameDHKey hSameSpk (rnd t 32), agree_comm])
    have hSameOpk := sameOPK_of_map_agree_eq_uncond
      (show o.map (agree (dhPk (rnd t 32)) ·) = opk'.map (agree · (rnd t 32)) by
        rw [← hdh4]; congr 1; funext x; exact (agree_of_sameDHKey hSameEk x).symm)
    cases hon with
    | false =>
      have hcomp := hinv.irCorrupt a ikA vkA r hreg
      have hne : r + 1 ≠ i := fun hEq => by cases BundleVerifyHelpers.evAt_unique (hEq ▸ hcomp) hBob
      exact .inr (.inl ⟨r + 1, hcomp, by omega⟩)
    | true =>
      obtain ⟨sA₀, hA₀, hikA₀, _⟩ := hinv.irHonest a ikA vkA r hreg
      cases dhPk_inj (hikA.symm.trans hikA₀); cases ikAt_owner_unique hA hA₀
      exact .inl ⟨b', ikA, dhPk sB, spk', opk', ek, ct, keys, t + 5, hAlice, hj, hSameSpk, hSameOpk⟩
  · exact .inr (.inl hcik)
  · exact .inr (.inr (.inl hcspk))
  · exact .inr (.inr (.inr hbdh))

/-- Alice initiator handshake secrecy on all reachable traces of the composed protocol. -/
theorem alice_initiator_secrecy : Security.AliceInitiatorSecrecy :=
  fun tr hreach => responderSecrecyQuery_of_spqrInv (spqrInv_of_reachable tr hreach)

/-- Bob responder handshake secrecy on all reachable traces of the composed protocol. -/
theorem bob_responder_secrecy : Security.BobResponderSecrecy :=
  fun tr hreach => initiatorSecrecyQuery_of_spqrInv (spqrInv_of_reachable tr hreach)

/-- Handshake authentication on all reachable traces of the composed protocol. -/
theorem authentication : Security.Authentication :=
  fun tr hreach => authenticationQuery_of_spqrInv (spqrInv_of_reachable tr hreach)

end Symbolic.Swarm.COMPOSED.CompInv
