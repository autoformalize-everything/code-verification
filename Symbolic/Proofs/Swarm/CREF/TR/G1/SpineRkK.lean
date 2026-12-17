/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSpineRkCore -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Specifications.Model.EquationalTheory.X25519

/-!
# Known-Peer-Key Seed Spine Invariant

Instantiates `TraceOkGen` with `K := (·.AttackerKnows T)` and `PEv := PQEventKnown T`, proving
`TraceOkRK` preservation and extracting `SpStateRkK` / `SpineRkK` on available session states.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1.Spine

cref_open
open DY.DiffieHellman
open DY.Libsignal.TripleRatchet (RecvChain TRState TRSignalMsg)

theorem attackerKnows_x25519Key {T : ExecTrace} {pk : DY.Bytes}
    (h : pk.AttackerKnows T) : (DY.X25519.normalizeX25519Key pk).AttackerKnows T := by
  unfold DY.X25519.normalizeX25519Key; have hpack := DY.Bytes.pack_view? DY.X25519.Variant.SubF pk
  rcases hv : pk.view? DY.X25519.Variant.SubF with _ | v; · exact h
  rw [hv] at hpack; dsimp only at hpack; rw [← hpack] at h
  exact DY.Bytes.AttackerKnows.prove DY.X25519.normalizeX25519Key.attackerKnowledge _ T ⟨v, h, rfl⟩

theorem dhHoleK_agree {T : ExecTrace} {pk : DY.Bytes} (t : Nat) (hpk : pk.AttackerKnows T) :
    DhHoleK (·.AttackerKnows T) (DY.Libsignal.PQXDH.agree pk (randTerm t 32)) :=
  ⟨DY.X25519.normalizeX25519Key pk, t, rfl, attackerKnows_x25519Key hpk⟩

private abbrev PQEventKnown (T : ExecTrace) (ev : DY.Libsignal.PQXDH.PQXDHEvent) : Prop :=
  ∀ (p : Participant) (ikPk vkPk : DY.Bytes) (honest : Bool),
    ev = .IdentityRegistered p ikPk vkPk honest → ikPk.AttackerKnows T

def TraceOkRK (T tr : ExecTrace) : Prop :=
  TraceOkGen T (·.AttackerKnows T) (LoggedIkmRk T) (PQEventKnown T) tr

theorem traceOkRK_nil (T : ExecTrace) : TraceOkRK T (DY.Trace.nil : ExecTrace) :=
  traceOkGen_nil T _ _ _

abbrev TracefulFK {α : Type} (T : ExecTrace) (k : Nat) (Q : α → Nat → Prop)
    (x : Traceful α) : Prop :=
  TracefulFloor TraceOkRK T k Q x

private theorem spHooksRK (T : ExecTrace) :
    SpineRkGenHooks T (·.AttackerKnows T) (LoggedIkmRk T) (PQEventKnown T) where
  reg _ _ _ h _ _ _ _ heq := by injection heq with _ hik; exact hik ▸ h
  nonReg _ hne _ _ _ _ h := (hne _ _ _ _ h).elim
  k_ak hle hx := attackerKnows_x25519Key (DY.Bytes.AttackerKnows_le _ _ _ hle hx)
  k_reg h := attackerKnows_x25519Key (h _ _ _ _ rfl)
  aliceB hlog hr _ := ⟨_, hlog, hr⟩
  bobB hlog hr _ := ⟨_, hlog, hr⟩

theorem tracefulFK_registerIdentity {T : ExecTrace} {k : Nat} (p : Participant) :
    TracefulFK T k (fun _ _ => True) (DY.Libsignal.PQXDH.registerIdentity p) :=
  tracefulFloor_registerIdentity_gen (spHooksRK T).reg p

theorem tracefulFK_genSignedPrekey {T : ExecTrace} {k : Nat} (b : Participant) (j : Nat) :
    TracefulFK T k (fun _ _ => True) (DY.Libsignal.PQXDH.genSignedPrekey b j) :=
  tracefulFloor_genSignedPrekey_gen (fun _ _ _ _ _ _ h => by cases h) b j

theorem tracefulFK_genPQPrekey {T : ExecTrace} {k : Nat} (b : Participant) (j : Nat) :
    TracefulFK T k (fun _ _ => True) (DY.Libsignal.PQXDH.genPQPrekey b j) :=
  tracefulFloor_genPQPrekey_gen (fun _ _ _ _ _ _ h => by cases h) b j

theorem tracefulFK_genOneTimePrekey {T : ExecTrace} {k : Nat} (b : Participant) :
    TracefulFK T k (fun _ _ => True) (DY.Libsignal.PQXDH.genOneTimePrekey b) :=
  tracefulFloor_genOneTimePrekey_gen (fun _ _ _ _ _ _ h => by cases h) b

theorem tracefulFK_run_snd {T : ExecTrace} {α : Type} {Q : α → Nat → Prop} {x : Traceful α}
    (hx : TracefulFK T 0 Q x) {tr : ExecTrace}
    (hT : ((x >>= fun _ => Pure.pure ()).run tr).2.val ≤ T) (htr : TraceOkRK T tr) :
    TraceOkRK T ((x >>= fun _ => Pure.pure ()).run tr).2.val :=
  TracefulFloor.run_snd hx hT htr

theorem traceOkRK_move_next {T tr : ExecTrace} {m : Move} (hT : m.next tr ≤ T)
    (htr : TraceOkRK T tr) : TraceOkRK T (m.next tr) :=
  traceOkGen_move_next (spHooksRK T) hT htr

theorem spStateRkK_of_mem_availableStates {r₀ : ProtocolSetup} {T tr : ExecTrace}
    (htr : TraceOkRK T tr) {st : TRState} (hst : st ∈ availableStates r₀ tr) :
    SpStateRkK (·.AttackerKnows T) (LoggedIkmRk T) tr.length st :=
  traceOkGen_of_mem_availableStates htr hst

theorem spStateRkK_runTrace {r₀ : ProtocolSetup} {ms : List Move} {st : TRState}
    (hst : st ∈ availableStates r₀ (runTraceMoves r₀ ms)) :
    SpStateRkK (·.AttackerKnows (runTraceMoves r₀ ms)) (LoggedIkmRk (runTraceMoves r₀ ms))
      (runTraceMoves r₀ ms).length st :=
  traceOkGen_of_mem_availableStates (traceOkGen_runTrace (spHooksRK _)) hst

theorem spineRkK_recvChain_runTrace {r₀ : ProtocolSetup} {ms : List Move} {st : TRState}
    {c : RecvChain} (hst : st ∈ availableStates r₀ (runTraceMoves r₀ ms)) (hc : c ∈ st.recv) :
    SpineRkK (·.AttackerKnows (runTraceMoves r₀ ms)) (LoggedIkmRk (runTraceMoves r₀ ms))
      false c.chainKey :=
  (spStateRkK_runTrace hst).recv c hc

theorem spineRkK_recvSeed_runTrace {r₀ : ProtocolSetup} {ms : List Move} {st : TRState}
    {msg : TRSignalMsg} {seed : DY.Bytes} (hst : st ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (hpk : msg.ratchetKey.AttackerKnows (runTraceMoves r₀ ms)) (hseed : recvSeed st msg = some seed) :
    SpineRkK (·.AttackerKnows (runTraceMoves r₀ ms)) (LoggedIkmRk (runTraceMoves r₀ ms))
      false seed :=
  spineRkK_of_recvSeed (spStateRkK_runTrace hst) (attackerKnows_x25519Key hpk) hseed

end Symbolic.Swarm.CREF.TR.G1.Spine
