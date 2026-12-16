/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.MoveEntryWP
import Symbolic.Proofs.Swarm.CREF.Prelude

/-!
# Identity-Key Shape Invariant

Proves `availableIkShapeId_all`: every `TRState` in `availableStates r₀ (runTraceMoves r₀ ms)`
satisfies `ShapeId st.myIk` and `ShapeId st.peerIk`, established via `MoveEntryWP`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1.Ik

cref_open
open DY.DiffieHellman
open DY.Libsignal.TripleRatchet
open Symbolic.Swarm.CREF.TR.G1 (ShapeId shapeId_dhPk shapeId_concat shapeId_literalToBytes
  shapeId_randTerm32)
open Symbolic.Proofs.DyWP.MoveEntryWP (EntrySpec TracefulAt MoveHooks)

abbrev IkStEntry := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)
abbrev IkPQStEntry :=
  PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)
abbrev IkPQEvEntry := DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent

theorem proj_inj_ik {E : Type} [ExecTraceTypes.Has E] (e : E) :
    (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = some e := by
  rw [TraceEntryHas.inj_proj_eq]

private abbrev TrStateIkOk (st : TRState) : Prop := ShapeId st.myIk ∧ ShapeId st.peerIk
private abbrev PQStateIkOk (st : DY.Libsignal.PQXDH.PQXDHState) : Prop :=
  st.kind = .identity → ShapeId st.sk
private abbrev PQEventIkOk (ev : DY.Libsignal.PQXDH.PQXDHEvent) : Prop :=
  ∀ (p : Participant) (ikPk vkPk : DY.Bytes) (honest : Bool),
    ev = .IdentityRegistered p ikPk vkPk honest → ShapeId ikPk

/-- Every entry of `tr` satisfies the identity-key `ShapeId` invariant. -/
def TraceIkOk (tr : ExecTrace) : Prop :=
  ∀ j (hj : j < tr.length),
    (∀ e : IkStEntry, TraceEntryHas.proj (tr.at j hj) = some e → TrStateIkOk e.st.state) ∧
    (∀ e : IkPQStEntry, TraceEntryHas.proj (tr.at j hj) = some e → PQStateIkOk e.st.state) ∧
    (∀ e : IkPQEvEntry, TraceEntryHas.proj (tr.at j hj) = some e → PQEventIkOk e.ev)

private def ikSpec : EntrySpec where
  Bound _ := True
  PTR _ _ _ st := TrStateIkOk st
  PPQ _ _ _ st := PQStateIkOk st
  PEv _ _ ev := PQEventIkOk ev
  bound_le _ h := h
  ptr_mono {_ _} _ {_ _ _} h := h
  ppq_mono {_ _} _ {_ _ _} h := h
  pev_mono {_ _} _ {_ _} h := h

theorem traceIkOk_nil : TraceIkOk (DY.Trace.nil : ExecTrace) := EntrySpec.TraceOk.nil ikSpec

/-- Monad combinator for `TraceIkOk` with a trace-free result predicate. -/
def TracefulIk {α : Type} (Q : α → Prop) (x : Traceful α) : Prop :=
  ∀ tr : ExecTrace, TraceIkOk tr → TraceIkOk (x.run tr).2.val ∧ ∀ a, (x.run tr).1 = some a → Q a

private theorem tracefulIk_of_at {α : Type} {Q : α → Prop} {x : Traceful α}
    (h : ∀ tr, TracefulAt ikSpec tr (fun _ a => Q a) x) : TracefulIk Q x :=
  fun tr htr => h tr htr trivial

theorem TracefulIk.pure {α : Type} {Q : α → Prop} {a : α} (ha : Q a) :
    TracefulIk Q (Pure.pure a) :=
  tracefulIk_of_at fun _ => TracefulAt.pure fun _ => ha

theorem TracefulIk.bind {α β : Type} {Q₁ : α → Prop} {Q₂ : β → Prop}
    {x : Traceful α} {f : α → Traceful β} (hx : TracefulIk Q₁ x)
    (hf : ∀ a : α, Q₁ a → TracefulIk Q₂ (f a)) : TracefulIk Q₂ (x >>= f) :=
  tracefulIk_of_at fun tr =>
    TracefulAt.bind (S := ikSpec) (Q₁ := fun _ a => Q₁ a) (fun htr _ => hx tr htr)
      fun tr₁ a _ ha htr₁ _ => hf a ha tr₁ htr₁

theorem tracefulIk_run_snd {α : Type} {Q : α → Prop} {x : Traceful α}
    (hx : TracefulIk Q x) {tr : ExecTrace} (htr : TraceIkOk tr) :
    TraceIkOk ((x >>= fun _ => Pure.pure ()).run tr).2.val :=
  (TracefulIk.bind hx (fun _ _ => TracefulIk.pure (Q := fun _ => True) trivial) tr htr).1

theorem shapeId_serializedIk {pk : DY.Bytes} (hpk : ShapeId pk) :
    ShapeId (DY.Libsignal.PQXDH.serializedIk pk) :=
  shapeId_concat (shapeId_literalToBytes _) hpk

theorem tracefulIk_registerIdentity (p : Participant) :
    TracefulIk (fun _ => True) (DY.Libsignal.PQXDH.registerIdentity p) :=
  tracefulIk_of_at fun _ => TracefulAt.registerIdentity_of p
    (fun _ _ _ _ _ _ _ h => by injection h with _ hik; subst hik; exact shapeId_dhPk (shapeId_randTerm32 _))
    (fun _ _ _ _ => shapeId_randTerm32 _)

theorem tracefulIk_genSignedPrekey (b : Participant) (idStateIdx : Nat) :
    TracefulIk (fun _ => True) (DY.Libsignal.PQXDH.genSignedPrekey b idStateIdx) :=
  tracefulIk_of_at fun _ => TracefulAt.genSignedPrekey_of b idStateIdx
    (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)

theorem tracefulIk_genPQPrekey (b : Participant) (idStateIdx : Nat) :
    TracefulIk (fun _ => True) (DY.Libsignal.PQXDH.genPQPrekey b idStateIdx) :=
  tracefulIk_of_at fun _ => TracefulAt.genPQPrekey_of b idStateIdx
    (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)

theorem tracefulIk_genOneTimePrekey (b : Participant) :
    TracefulIk (fun _ => True) (DY.Libsignal.PQXDH.genOneTimePrekey b) :=
  tracefulIk_of_at fun _ => TracefulAt.genOneTimePrekey_of b
    (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h)

private theorem ikHooks : MoveHooks ikSpec :=
  { nonReg := fun _ _ hne _ p ik vk h heq => (hne p ik vk h heq).elim
    aliceStart := fun _ a b idStateIdx regIdxB bh =>
      TracefulAt.aliceStart_of (fun _ _ hne _ p ik vk h heq => (hne p ik vk h heq).elim)
        a b idStateIdx regIdxB bh
        fun _ _ _ _ _ _ _ hppq _ hpev _ _ _ hikA _ _ _ _ _ _ _ =>
          ⟨shapeId_serializedIk (hikA ▸ shapeId_dhPk (hppq rfl)),
            shapeId_serializedIk (hpev _ _ _ _ rfl)⟩
    bobStart := fun _ b a kh regIdxA mh pqIdx spqrMsgIdx =>
      TracefulAt.bobStart_of (fun _ _ hne _ p ik vk h heq => (hne p ik vk h heq).elim)
        b a kh regIdxA mh pqIdx spqrMsgIdx
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hppq_ik _ _ _ _ _ _ hpev _ _ _ hikB _ _ _ _ _ _ _ _ _ _ _ =>
          ⟨shapeId_serializedIk (hikB ▸ shapeId_dhPk (hppq_ik rfl)),
            shapeId_serializedIk (hpev _ _ _ _ rfl)⟩
    encrypt := fun _ _ _ _ _ _ _ hst _ _ => hst
    noRatchet := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hst _ _ _ _ _ _ => hst
    ratchet := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst _ _ _ _ _ _ _ => hst
    decryptSkipped := fun _ _ _ _ _ _ _ _ _ _ hst _ _ _ => hst }

theorem traceIkOk_move_next {tr : ExecTrace} {m : Move} (htr : TraceIkOk tr) :
    TraceIkOk (m.next tr) :=
  ikHooks.move_next (fun _ a b withOpk =>
    TracefulAt.setupAct_of (S := ikSpec) (fun tr' p htr' _ => tracefulIk_registerIdentity p tr' htr')
      (fun tr' b j htr' _ => tracefulIk_genSignedPrekey b j tr' htr')
      (fun tr' b j htr' _ => tracefulIk_genPQPrekey b j tr' htr')
      (fun tr' b htr' _ => tracefulIk_genOneTimePrekey b tr' htr') a b withOpk) htr trivial

theorem shapeId_of_traceIkOk_stored {tr : ExecTrace} (htr : TraceIkOk tr)
    {p : Participant} {j : Nat} {st : TRState}
    (hat : (tr.at? j : Option IkStEntry) = some ⟨⟨p, st⟩⟩) :
    ShapeId st.myIk ∧ ShapeId st.peerIk :=
  (EntrySpec.TraceOk.at?_tr (S := ikSpec) htr hat).2

/-- Every available session state on `runTraceMoves r₀ ms` has `ShapeId` identity keys. -/
theorem availableIkShapeId_all (r₀ : ProtocolSetup) (ms : List Move) :
    ∀ st ∈ availableStates r₀ (runTraceMoves r₀ ms), ShapeId st.myIk ∧ ShapeId st.peerIk := by
  intro _ hst
  have htr := ikSpec.runMoves_of (fun _ _ h _ => traceIkOk_move_next h)
    (r₀.setupMove :: ms) DY.Trace.nil traceIkOk_nil trivial
  obtain ⟨_, _, _, h⟩ := EntrySpec.TraceOk.of_mem_availableStates (S := ikSpec) htr hst
  exact h

end Symbolic.Swarm.CREF.TR.G1.Ik
