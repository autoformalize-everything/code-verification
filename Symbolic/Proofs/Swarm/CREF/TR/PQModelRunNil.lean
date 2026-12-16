/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
import Mathlib.Data.List.Basic
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TRView
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random

/-!
# Initial Setup Trace and Empty Composed Model Run

Proves that for any well-formed `ProtocolSetupWF r`, the empty move list forms a valid composed
`ModelRun r []` (`modelRun_nil_pq` / `modelRun_nil`), together with explicit `setupTr1`..`setupTr5`
characterizations, `newRandoms` evaluations, and setup reachability (`setupTrace_reachable`).
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.TR

open DY.Libsignal.PQXDH (PQXDHEvent PQXDHState)

cref_open

attribute [local simp] DY.Trace.append_eq_1 DY.Trace.length_eq_1 DY.Trace.length_eq_2

/-! ## Propositional `Trace.at?` and `newRandoms` append lemmas -/

theorem proj_inj_eq {E : Type} [ExecTraceTypes.Has E] (e : E) :
    (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = some e := by
  rw [TraceEntryHas.inj_proj_eq]

theorem at?_append_of_lt {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) {i : Nat} (hi : i < tr.length) :
    ((tr.append e).at? i : Option E2) = (tr.at? i : Option E2) :=
  at?_append_lt tr e hi

theorem at?_append_eq_of_proj {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) {i : Nat} (hi : i = tr.length) (o : Option E2)
    (hproj : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E2) = o) :
    ((tr.append e).at? i : Option E2) = o :=
  hi ▸ (at?_append_length tr e).trans hproj

theorem at?_append_self {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    ((tr.append e).at? tr.length : Option E) = some e :=
  at?_append_self' tr e

theorem at?_append_eq {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
    {i : Nat} (hi : i = tr.length) :
    ((tr.append e).at? i : Option E) = some e :=
  hi ▸ at?_append_self' tr e

theorem newIndices_nil_append {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    newIndices Trace.nil (tr.append e) = newIndices Trace.nil tr ++ [tr.length] :=
  newIndices_append (by simp) e

theorem newRandoms_nil : newRandoms Trace.nil Trace.nil = [] := newRandoms_self Trace.nil

theorem newRandoms_append_aux {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    newRandoms Trace.nil (tr.append e) = newRandoms Trace.nil tr ++
        (((tr.append e).at? tr.length : Option DY.Random.ExecEntryT).map
          fun r => (randTerm tr.length r.length, r.length)).toList :=
  newRandoms_append (by simp) e

abbrev EvE (ev : PQXDHEvent) : DY.ProtocolEvent.ExecEntryT PQXDHEvent :=
  DY.ProtocolEvent.ExecEntryT.mk ev
abbrev NetE (b : DY.Bytes) : DY.Network.ExecEntryT := DY.Network.ExecEntryT.mk b
abbrev StE (me : DY.Participant) (st : PQXDHState) :=
  DY.PersistentGlobalState.State.ExecEntryT.mk
    ({ participant := me, state := st } : DY.PersistentLocalState.LocalState PQXDHState)
abbrev RndE (n : Nat) : DY.Random.ExecEntryT := DY.Random.ExecEntryT.mk n

theorem newRandoms_append_rnd (tr : ExecTrace) (n : Nat) :
    newRandoms Trace.nil (tr.append (RndE n)) =
      newRandoms Trace.nil tr ++ [(randTerm tr.length n, n)] :=
  CREF.newRandoms_append_rnd (by simp) n

theorem newRandoms_append_nonRnd {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
    (hproj : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option DY.Random.ExecEntryT) = none) :
    newRandoms Trace.nil (tr.append e) = newRandoms Trace.nil tr :=
  newRandoms_append_of_proj (by simp) e hproj

/-! ## Symbolic `Runs` combinators for `setupAct` -/

@[expose] def Runs {α : Type} (x : Traceful α) (tr : ExecTrace) (a : α) (tr' : ExecTrace) : Prop :=
  (x.run tr).1 = some a ∧ (x.run tr).2.val = tr'

theorem Runs.bind {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr tr1 tr2 : ExecTrace} {a : α} {b : β} (h1 : Runs x tr a tr1) (h2 : Runs (f a) tr1 b tr2) :
    Runs (x >>= f) tr b tr2 := by
  obtain ⟨h1a, h1b⟩ := h1; obtain ⟨h2a, h2b⟩ := h2
  rcases hx : x.run tr with ⟨o, t, ht⟩; rw [hx] at h1a h1b; cases h1a; cases h1b
  rcases hf : (f a).run t with ⟨o', t', ht'⟩; rw [hf] at h2a h2b; cases h2a; cases h2b
  refine ⟨?_, ?_⟩ <;> rw [Traceful.run_bind, hx] <;> dsimp only <;> rw [hf]

theorem Runs.pure {α : Type} (a : α) (tr : ExecTrace) : Runs (Pure.pure a : Traceful α) tr a tr := by
  simp [Runs, Traceful.run_pure]

theorem Runs.getEntry {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {i : Nat} {e : E}
    (h : tr.at? i = some e) : Runs (DY.getEntry i : Traceful E) tr e tr := by
  simp [Runs, DY.getEntry_eq_1, Traceful.run_mk, h]

theorem Runs.appendEntry {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    Runs (DY.appendEntry e) tr tr.length (tr.append e) := by
  simp [Runs, DY.appendEntry_eq_1, Traceful.run_mk]

theorem Runs.guard {p : Prop} [Decidable p] (tr : ExecTrace) (h : p) :
    Runs (_root_.guard p : Traceful Unit) tr () tr := by
  simp [Runs, _root_.guard, h, Traceful.run_pure]

theorem Runs.logEvent (tr : ExecTrace) (ev : PQXDHEvent) :
    Runs (DY.ProtocolEvent.logEvent ev) tr () (tr.append (EvE ev)) := by
  rw [DY.ProtocolEvent.logEvent_eq_1]; exact Runs.bind (Runs.appendEntry tr _) (Runs.pure _ _)

theorem Runs.genRand (tr : ExecTrace) (n : Nat) :
    Runs (DY.Random.genRand n) tr (randTerm tr.length n) (tr.append (RndE n)) := by
  rw [DY.Random.genRand_eq_1]; exact Runs.bind (Runs.appendEntry tr _) (Runs.pure _ _)

theorem Runs.sendMessage (tr : ExecTrace) (b : DY.Bytes) :
    Runs (DY.Network.sendMessage b) tr tr.length (tr.append (NetE b)) := by
  rw [DY.Network.sendMessage_eq_1]; exact Runs.appendEntry _ _

theorem Runs.storeLocalState (tr : ExecTrace) (me : DY.Participant) (st : PQXDHState) :
    Runs (DY.PersistentLocalState.storeLocalState me st) tr tr.length (tr.append (StE me st)) := by
  rw [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1]
  exact Runs.appendEntry _ _

theorem Runs.getKey {tr : ExecTrace} {me : DY.Participant} {h : Nat}
    {kind : DY.Libsignal.PQXDH.KeyKind} {sk : DY.Bytes}
    (hst : tr.at? h = some (StE me { kind, sk })) :
    Runs (DY.Libsignal.PQXDH.getKey me h kind) tr sk tr := by
  unfold DY.Libsignal.PQXDH.getKey
  simp only [DY.PersistentLocalState.getLocalState_eq_1, DY.PersistentGlobalState.getGlobalState_eq_1]
  exact Runs.bind (Runs.bind (Runs.bind (Runs.getEntry hst) (Runs.pure _ _))
    (Runs.bind (Runs.guard _ rfl) (Runs.pure _ _))) (Runs.bind (Runs.guard _ rfl) (Runs.pure _ _))

theorem Runs.requireTracePredicate {p : ExecTrace → Bool} {tr : ExecTrace} (h : p tr = true) :
    Runs (DY.Libsignal.PQXDH.guardTrace p) tr () tr := by
  simp [Runs, DY.Libsignal.PQXDH.guardTrace, Traceful.run_mk, h]

/-! ## Explicit setup traces -/

@[expose] def setupTr1 (a : DY.Participant) : ExecTrace :=
  ((((Trace.nil.append (RndE 32)).append
    (EvE (.IdentityRegistered a (DY.DiffieHellman.dhPk (randTerm 0 32))
      (DY.Signature.vk (randTerm 0 32)) true))).append
    (NetE (DY.DiffieHellman.dhPk (randTerm 0 32)))).append
    (NetE (DY.Signature.vk (randTerm 0 32)))).append
    (StE a { kind := .identity, sk := randTerm 0 32 })

@[expose] def setupTr2 (a b : DY.Participant) : ExecTrace :=
  (((((setupTr1 a).append (RndE 32)).append
    (EvE (.IdentityRegistered b (DY.DiffieHellman.dhPk (randTerm 5 32))
      (DY.Signature.vk (randTerm 5 32)) true))).append
    (NetE (DY.DiffieHellman.dhPk (randTerm 5 32)))).append
    (NetE (DY.Signature.vk (randTerm 5 32)))).append
    (StE b { kind := .identity, sk := randTerm 5 32 })

@[expose] def setupTr3 (a b : DY.Participant) : ExecTrace :=
  ((((((setupTr2 a b).append (RndE 32)).append (RndE 64)).append
    (EvE (.SignedPrekeyPublished b (DY.DiffieHellman.dhPk (randTerm 10 32))))).append
    (StE b { kind := .signedPrekey, sk := randTerm 10 32 })).append
    (NetE (DY.DiffieHellman.dhPk (randTerm 10 32)))).append
    (NetE (DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
      (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32)))))

@[expose] def setupTr4 (a b : DY.Participant) : ExecTrace :=
  ((((((setupTr3 a b).append (RndE 64)).append (RndE 64)).append
    (EvE (.PQPrekeyPublished b (DY.PQKem.kemPk (randTerm 16 64))))).append
    (StE b { kind := .pqPrekey, sk := randTerm 16 64 })).append
    (NetE (DY.PQKem.kemPk (randTerm 16 64)))).append
    (NetE (DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
      (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))))

@[expose] def setupTr5 (a b : DY.Participant) : ExecTrace :=
  ((((setupTr4 a b).append (RndE 32)).append
    (EvE (.OneTimePrekeyPublished b (DY.DiffieHellman.dhPk (randTerm 22 32))))).append
    (StE b { kind := .oneTimePrekey, sk := randTerm 22 32 })).append
    (NetE (DY.DiffieHellman.dhPk (randTerm 22 32)))

private theorem runs_registerIdentity_step {tr : ExecTrace} {p : DY.Participant} {n : Nat}
    (hlen : tr.length = n) (hpred : (!DY.Libsignal.PQXDH.isRegisteredB tr p) = true) :
    Runs (DY.Libsignal.PQXDH.registerIdentity p) tr (n + 4)
      (((((tr.append (RndE 32)).append
        (EvE (.IdentityRegistered p (DY.DiffieHellman.dhPk (randTerm n 32))
          (DY.Signature.vk (randTerm n 32)) true))).append
        (NetE (DY.DiffieHellman.dhPk (randTerm n 32)))).append
        (NetE (DY.Signature.vk (randTerm n 32)))).append
        (StE p { kind := .identity, sk := randTerm n 32 })) := by
  unfold DY.Libsignal.PQXDH.registerIdentity
  refine Runs.bind (Runs.requireTracePredicate hpred) (Runs.bind (Runs.genRand _ _) ?_)
  rw [hlen]
  refine Runs.bind (Runs.logEvent _ _) (Runs.bind (Runs.sendMessage _ _)
    (Runs.bind (Runs.sendMessage _ _) ?_))
  convert Runs.storeLocalState _ _ _ using 2
  simp [hlen]

theorem runs_registerIdentity_a (a : DY.Participant) :
    Runs (DY.Libsignal.PQXDH.registerIdentity a) Trace.nil 4 (setupTr1 a) :=
  runs_registerIdentity_step DY.Trace.length_eq_1 (by
    simp only [DY.Libsignal.PQXDH.isRegisteredB, DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?,
      DY.Trace.length_eq_1]; rfl)

theorem setupTr1_at?_ev_0 (a : DY.Participant) :
    ((setupTr1 a).at? 0 : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none := by
  unfold setupTr1
  repeat (rw [at?_append_of_lt]; swap; focus (simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2]; done))
  exact at?_append_eq_of_proj _ _ (by simp [DY.Trace.length_eq_1]) none rfl

theorem setupTr1_at?_ev_1 (a : DY.Participant) :
    ((setupTr1 a).at? 1 : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
      some (EvE (.IdentityRegistered a (DY.DiffieHellman.dhPk (randTerm 0 32))
        (DY.Signature.vk (randTerm 0 32)) true)) := by
  unfold setupTr1
  repeat (rw [at?_append_of_lt]; swap; focus (simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2]; done))
  exact at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])

theorem setupTr1_at?_ev_2 (a : DY.Participant) :
    ((setupTr1 a).at? 2 : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none := by
  unfold setupTr1
  repeat (rw [at?_append_of_lt]; swap; focus (simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2]; done))
  exact at?_append_eq_of_proj _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2]) none rfl

theorem setupTr1_at?_ev_3 (a : DY.Participant) :
    ((setupTr1 a).at? 3 : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none := by
  unfold setupTr1
  rw [at?_append_of_lt _ _ (by simp)]
  exact at?_append_eq_of_proj _ _ (by simp) none rfl

theorem setupTr1_at?_ev_4 (a : DY.Participant) :
    ((setupTr1 a).at? 4 : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none := by
  unfold setupTr1; exact at?_append_eq_of_proj _ _ (by simp) none rfl

theorem not_isRegisteredB_setupTr1 {a b : DY.Participant} (hNe : a ≠ b) :
    (!DY.Libsignal.PQXDH.isRegisteredB (setupTr1 a) b) = true := by
  have hlen : (setupTr1 a).length = 5 := by simp [setupTr1]
  have hrng : List.range 5 = [0, 1, 2, 3, 4] := rfl
  unfold DY.Libsignal.PQXDH.isRegisteredB
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, hlen, hrng]
  simp only [List.any_cons, List.any_nil, Bool.or_false, setupTr1_at?_ev_0, setupTr1_at?_ev_1,
    setupTr1_at?_ev_2, setupTr1_at?_ev_3, setupTr1_at?_ev_4, beq_false_of_ne hNe]; rfl

theorem runs_registerIdentity_b {a b : DY.Participant} (hNe : a ≠ b) :
    Runs (DY.Libsignal.PQXDH.registerIdentity b) (setupTr1 a) 9 (setupTr2 a b) :=
  runs_registerIdentity_step (by simp [setupTr1]) (not_isRegisteredB_setupTr1 hNe)

theorem setupTr2_at?_9 (a b : DY.Participant) :
    (setupTr2 a b).at? 9 = some (StE b { kind := .identity, sk := randTerm 5 32 }) := by
  unfold setupTr2; exact at?_append_eq _ _ (by simp [setupTr1])

theorem setupTr2_length (a b : DY.Participant) : (setupTr2 a b).length = 10 := by
  simp [setupTr2, setupTr1]

theorem setupTr3_at?_9 (a b : DY.Participant) :
    (setupTr3 a b).at? 9 = some (StE b { kind := .identity, sk := randTerm 5 32 }) := by
  unfold setupTr3
  repeat rw [at?_append_of_lt _ _ (by simp [setupTr2_length])]
  exact setupTr2_at?_9 a b

theorem runs_genSignedPrekey (a b : DY.Participant) :
    Runs (DY.Libsignal.PQXDH.genSignedPrekey b 9) (setupTr2 a b) 13 (setupTr3 a b) := by
  unfold DY.Libsignal.PQXDH.genSignedPrekey
  have h10 := setupTr2_length a b
  have h11 : ((setupTr2 a b).append (RndE 32)).length = 11 := by simp [h10]
  refine Runs.bind (Runs.getKey (setupTr2_at?_9 a b)) (Runs.bind (Runs.genRand _ _) ?_)
  rw [h10]; refine Runs.bind (Runs.genRand _ _) ?_; rw [h11]
  refine Runs.bind (Runs.logEvent _ _) (Runs.bind (Runs.storeLocalState _ _ _)
    (Runs.bind (Runs.sendMessage _ _) (Runs.bind (Runs.sendMessage _ _) ?_)))
  convert Runs.pure _ _ using 2 <;> [simp [h10]; rfl]

theorem runs_genPQPrekey (a b : DY.Participant) :
    Runs (DY.Libsignal.PQXDH.genPQPrekey b 9) (setupTr3 a b) 19 (setupTr4 a b) := by
  unfold DY.Libsignal.PQXDH.genPQPrekey
  have h16 : (setupTr3 a b).length = 16 := by simp [setupTr3, setupTr2_length]
  have h17 : ((setupTr3 a b).append (RndE 64)).length = 17 := by simp [h16]
  refine Runs.bind (Runs.getKey (setupTr3_at?_9 a b)) (Runs.bind (Runs.genRand _ _) ?_)
  rw [h16]; refine Runs.bind (Runs.genRand _ _) ?_; rw [h17]
  refine Runs.bind (Runs.logEvent _ _) (Runs.bind (Runs.storeLocalState _ _ _)
    (Runs.bind (Runs.sendMessage _ _) (Runs.bind (Runs.sendMessage _ _) ?_)))
  convert Runs.pure _ _ using 2 <;> [simp [h16]; rfl]

theorem runs_genOneTimePrekey (a b : DY.Participant) :
    Runs (DY.Libsignal.PQXDH.genOneTimePrekey b) (setupTr4 a b) 24 (setupTr5 a b) := by
  unfold DY.Libsignal.PQXDH.genOneTimePrekey
  have h22 : (setupTr4 a b).length = 22 := by simp [setupTr4, setupTr3, setupTr2_length]
  refine Runs.bind (Runs.genRand _ _) ?_; rw [h22]
  refine Runs.bind (Runs.logEvent _ _) (Runs.bind (Runs.storeLocalState _ _ _)
    (Runs.bind (Runs.sendMessage _ _) ?_))
  convert Runs.pure _ _ using 2 <;> [simp [h22]; rfl]

/-! ## Evaluating `newRandoms` on `setupTr4` and `setupTr5` -/

theorem newRandoms_setupTr1 (a : DY.Participant) :
    newRandoms Trace.nil (setupTr1 a) = [(randTerm 0 32, 32)] := by
  unfold setupTr1
  repeat rw [newRandoms_append_nonRnd _ _ rfl]
  rw [newRandoms_append_rnd, newRandoms_nil]; simp

theorem newRandoms_setupTr2 (a b : DY.Participant) :
    newRandoms Trace.nil (setupTr2 a b) = [(randTerm 0 32, 32), (randTerm 5 32, 32)] := by
  unfold setupTr2
  repeat rw [newRandoms_append_nonRnd _ _ rfl]
  rw [newRandoms_append_rnd, newRandoms_setupTr1]; simp [setupTr1]

theorem newRandoms_setupTr3 (a b : DY.Participant) : newRandoms Trace.nil (setupTr3 a b) =
    [(randTerm 0 32, 32), (randTerm 5 32, 32), (randTerm 10 32, 32), (randTerm 11 64, 64)] := by
  unfold setupTr3
  repeat rw [newRandoms_append_nonRnd _ _ rfl]
  rw [newRandoms_append_rnd, newRandoms_append_rnd, newRandoms_setupTr2]; simp [setupTr2_length]

theorem newRandoms_setupTr4 (a b : DY.Participant) : newRandoms Trace.nil (setupTr4 a b) =
    [(randTerm 0 32, 32), (randTerm 5 32, 32), (randTerm 10 32, 32), (randTerm 11 64, 64),
     (randTerm 16 64, 64), (randTerm 17 64, 64)] := by
  unfold setupTr4
  repeat rw [newRandoms_append_nonRnd _ _ rfl]
  rw [newRandoms_append_rnd, newRandoms_append_rnd, newRandoms_setupTr3]
  simp [setupTr3, setupTr2_length]

theorem newRandoms_setupTr5 (a b : DY.Participant) : newRandoms Trace.nil (setupTr5 a b) =
    [(randTerm 0 32, 32), (randTerm 5 32, 32), (randTerm 10 32, 32), (randTerm 11 64, 64),
     (randTerm 16 64, 64), (randTerm 17 64, 64), (randTerm 22 32, 32)] := by
  unfold setupTr5
  repeat rw [newRandoms_append_nonRnd _ _ rfl]
  rw [newRandoms_append_rnd, newRandoms_setupTr4]; simp [setupTr4, setupTr3, setupTr2_length]

attribute [local irreducible] setupTr1 setupTr2 setupTr3 setupTr4 setupTr5

theorem runs_setupAct (a b : DY.Participant) (withOpk : Bool) (hNe : a ≠ b) :
    Runs (setupAct a b withOpk) Trace.nil () (if withOpk then setupTr5 a b else setupTr4 a b) := by
  unfold setupAct
  refine Runs.bind (runs_registerIdentity_a a) (Runs.bind (runs_registerIdentity_b hNe)
    (Runs.bind (runs_genSignedPrekey a b) (Runs.bind (runs_genPQPrekey a b) ?_)))
  cases withOpk with
  | false => exact Runs.pure () _
  | true => exact Runs.bind (runs_genOneTimePrekey a b) (Runs.pure () _)

theorem setupTrace_eq (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupTrace r = if r.withOpk then setupTr5 r.alice r.bob else setupTr4 r.alice r.bob :=
  (runs_setupAct r.alice r.bob r.withOpk hNe).2

/-! ## Reachability of the setup steps -/

def ReachStep {α : Type} (x : Traceful α) : Prop :=
  ∀ tr : ExecTrace, tr.Reachable DY.Libsignal.Composed.reachability →
    ((x.run tr).2.val).Reachable DY.Libsignal.Composed.reachability

theorem ReachStep.pure {α : Type} (a : α) : ReachStep (Pure.pure a : Traceful α) :=
  fun _ h => by simpa [Traceful.run_pure] using h

theorem ReachStep.bind {α β : Type} {x : Traceful α} {f : α → Traceful β}
    (hx : ReachStep x) (hf : ∀ a, ReachStep (f a)) : ReachStep (x >>= f) := by
  intro tr htr; rw [Traceful.run_bind]
  rcases h : x.run tr with ⟨_ | a, trMid, _⟩
  · have := hx tr htr; rwa [h] at this
  · have := hx tr htr; rw [h] at this; exact hf a trMid this

theorem ReachStep.registerIdentity (p : Participant) :
    ReachStep (DY.Libsignal.PQXDH.registerIdentity p) := fun tr h =>
  (Traceful.PreservesReachability_base DY.Libsignal.PQXDH.registerIdentity.reachability
    DY.Libsignal.Composed.reachability p tr h trivial).1

theorem ReachStep.genSignedPrekey (b : Participant) (i : Nat) :
    ReachStep (DY.Libsignal.PQXDH.genSignedPrekey b i) := fun tr h =>
  (Traceful.PreservesReachability_base DY.Libsignal.PQXDH.genSignedPrekey.reachability
    DY.Libsignal.Composed.reachability (b, i) tr h trivial).1

theorem ReachStep.genPQPrekey (b : Participant) (i : Nat) :
    ReachStep (DY.Libsignal.PQXDH.genPQPrekey b i) := fun tr h =>
  (Traceful.PreservesReachability_base DY.Libsignal.PQXDH.genPQPrekey.reachability
    DY.Libsignal.Composed.reachability (b, i) tr h trivial).1

theorem ReachStep.genOneTimePrekey (b : Participant) :
    ReachStep (DY.Libsignal.PQXDH.genOneTimePrekey b) := fun tr h =>
  (Traceful.PreservesReachability_base DY.Libsignal.PQXDH.genOneTimePrekey.reachability
    DY.Libsignal.Composed.reachability b tr h trivial).1

theorem ReachStep.setupAct (a b : Participant) (withOpk : Bool) :
    ReachStep (DY.Libsignal.Composed.Refinement.setupAct a b withOpk) := by
  unfold DY.Libsignal.Composed.Refinement.setupAct
  refine ReachStep.bind (ReachStep.registerIdentity a) fun _ =>
    ReachStep.bind (ReachStep.registerIdentity b) fun hB =>
    ReachStep.bind (ReachStep.genSignedPrekey b hB) fun _ =>
    ReachStep.bind (ReachStep.genPQPrekey b hB) fun _ => ?_
  cases withOpk with
  | false => exact ReachStep.pure ()
  | true => exact ReachStep.bind (ReachStep.genOneTimePrekey b) fun _ => ReachStep.pure ()

/-! ## Main theorems -/

theorem setupRandoms_eq (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) : setupRandoms r =
    if r.withOpk then
      [randTerm 0 32, randTerm 5 32, randTerm 10 32, randTerm 11 64,
       randTerm 16 64, randTerm 17 64, randTerm 22 32]
    else
      [randTerm 0 32, randTerm 5 32, randTerm 10 32, randTerm 11 64,
       randTerm 16 64, randTerm 17 64] := by
  rw [setupRandoms, setupTrace_eq r hNe]
  cases r.withOpk <;> simp only [Bool.false_eq_true, ↓reduceIte, newRandoms_setupTr4,
    newRandoms_setupTr5] <;> rfl

theorem setupRandoms_length (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    (setupRandoms r).length = (if r.withOpk then 7 else 6) := by
  rw [setupRandoms_eq r hNe]; cases r.withOpk <;> rfl

theorem setupTrace_reachable (r : ProtocolSetup) :
    (setupTrace r).Reachable DY.Libsignal.Composed.reachability :=
  ReachStep.setupAct r.alice r.bob r.withOpk Trace.nil .Base

/-- The empty move list forms a valid composed `ModelRun` for any well-formed setup `r`. -/
theorem modelRun_nil_pq (r : ProtocolSetup) (hwf : ProtocolSetupWF r) : ModelRun r [] := by
  refine ⟨setupRandoms_length r hwf.1, (fun _ h => nomatch h), ⟨?_, trivial, fun _ => ?_⟩,
    rfl, rfl, (fun _ h => nomatch h), fun _ _ _ _ _ _ _ _ hi => by simp at hi⟩
  · rw [runTraceMoves, runMoves, setupMove_next_nil]; exact setupTrace_reachable r
  · rw [List.take_nil, runTraceMoves, runMoves, setupMove_next_nil]; exact setupTrace_reachable r

alias modelRun_nil := modelRun_nil_pq

end Symbolic.Swarm.CREF.TR
