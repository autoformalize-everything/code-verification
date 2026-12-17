/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SpecLemmas.ModelProofDefs
public import Symbolic.Specifications.Refinement.ModelTraces
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil

/-!
# Composed Setup-Trace Stepping

Defines the intermediate setup traces `setupTr1`..`setupTr5` for `Composed.Refinement.setupTrace`
and characterizes `setupTrace` when `r.alice = r.bob`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure

open DY DY.Comparse DY.Libsignal
open DY.Libsignal.PQXDH (guardTrace registerIdentity)
open DY.Libsignal.Composed.Refinement (randTerm)

private def Fails {α : Type} [DY.ExecTraceTypes] (x : DY.Traceful α) (tr tr' : DY.ExecTrace) :
    Prop :=
  (x.run tr).1 = none ∧ (x.run tr).2.val = tr'

private theorem Fails.bind_left {α β : Type} [DY.ExecTraceTypes] {x : DY.Traceful α}
    (f : α → DY.Traceful β) {tr tr1 : DY.ExecTrace} (h1 : Fails x tr tr1) :
    Fails (x >>= f) tr tr1 := by
  obtain ⟨h1a, h1b⟩ := h1; rcases hx : x.run tr with ⟨o, t, ht⟩
  rw [hx] at h1a h1b; cases h1a; cases h1b
  refine ⟨?_, ?_⟩ <;> rw [DY.Traceful.run_bind, hx]

private theorem Fails.bind_right {α β : Type} [DY.ExecTraceTypes] {x : DY.Traceful α}
    {f : α → DY.Traceful β} {tr tr1 tr2 : DY.ExecTrace} {a : α}
    (h1 : (x.run tr).1 = some a ∧ (x.run tr).2.val = tr1) (h2 : Fails (f a) tr1 tr2) :
    Fails (x >>= f) tr tr2 := by
  obtain ⟨h1a, h1b⟩ := h1; obtain ⟨h2a, h2b⟩ := h2
  rcases hx : x.run tr with ⟨o, t, ht⟩; rw [hx] at h1a h1b; cases h1a; cases h1b
  rcases hf : (f a).run t with ⟨o', t', ht'⟩; rw [hf] at h2a h2b; cases h2a; cases h2b
  refine ⟨?_, ?_⟩ <;> rw [DY.Traceful.run_bind, hx] <;> dsimp only <;> rw [hf]

section SetupStepping

open scoped DY.Libsignal.Composed
attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecTrace
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instExecTraceTypes_symbolic

attribute [local irreducible] Bind.bind

abbrev EvE (ev : DY.Libsignal.PQXDH.PQXDHEvent) :
    DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent :=
  DY.ProtocolEvent.ExecEntryT.mk ev

abbrev NetE (b : DY.Bytes) : DY.Network.ExecEntryT := DY.Network.ExecEntryT.mk b

abbrev StE (me : DY.Participant) (st : DY.Libsignal.PQXDH.PQXDHState) :=
  DY.PersistentGlobalState.State.ExecEntryT.mk
    ({ participant := me, state := st } :
      DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)

abbrev RndE (n : Nat) : DY.Random.ExecEntryT := DY.Random.ExecEntryT.mk n

@[expose] def setupTr1 (a : DY.Participant) : DY.ExecTrace :=
  ((((Trace.nil.append (RndE 32)).append
    (EvE (.IdentityRegistered a (DY.DiffieHellman.dhPk (randTerm 0 32))
      (DY.Signature.vk (randTerm 0 32)) true))).append
    (NetE (DY.DiffieHellman.dhPk (randTerm 0 32)))).append
    (NetE (DY.Signature.vk (randTerm 0 32)))).append
    (StE a { kind := .identity, sk := randTerm 0 32 })

def setupTr2 (a b : DY.Participant) : DY.ExecTrace :=
  _root_.Symbolic.Swarm.CREF.TR.setupTr2 a b

def setupTr3 (a b : DY.Participant) : DY.ExecTrace :=
  _root_.Symbolic.Swarm.CREF.TR.setupTr3 a b

def setupTr4 (a b : DY.Participant) : DY.ExecTrace :=
  _root_.Symbolic.Swarm.CREF.TR.setupTr4 a b

def setupTr5 (a b : DY.Participant) : DY.ExecTrace :=
  _root_.Symbolic.Swarm.CREF.TR.setupTr5 a b

theorem setupTrace_eq_self (r : Composed.Refinement.ProtocolSetup) (hEq : r.alice = r.bob) :
    Composed.Refinement.setupTrace r = setupTr1 r.alice := by
  have hnot : (!DY.Libsignal.PQXDH.isRegisteredB (setupTr1 r.alice) r.alice) = false := by
    unfold DY.Libsignal.PQXDH.isRegisteredB setupTr1
    rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?]
    simp [List.range_succ, Trace.at?, DY.Trace.append_eq_1, DY.Trace.length_eq_1,
      DY.Trace.length_eq_2, DY.Trace.at_eq_2]
    intro _ h _ _; exact absurd h (by change (r.alice == r.alice) ≠ false; simp)
  have hf_guard : Fails (guardTrace fun tr => !DY.Libsignal.PQXDH.isRegisteredB tr r.alice)
      (setupTr1 r.alice) (setupTr1 r.alice) := by
    unfold Fails guardTrace; simp only [DY.Traceful.run_mk, hnot]; exact ⟨rfl, trivial⟩
  have h : Fails (Composed.Refinement.setupAct r.alice r.bob r.withOpk) Trace.nil (setupTr1 r.alice) := by
    unfold Composed.Refinement.setupAct; rw [← hEq]
    exact Fails.bind_right (_root_.Symbolic.Swarm.CREF.TR.runs_registerIdentity_a r.alice)
      (Fails.bind_left _ (by unfold registerIdentity; exact Fails.bind_left _ hf_guard))
  exact h.2

end SetupStepping

end Symbolic.Swarm.CREF.CliPure
