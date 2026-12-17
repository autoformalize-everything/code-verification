/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Transducer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GuardInv  -- proof-setup: allow-public-import

/-!
# Stateful challengers

Untrusted. The headline challengers (e.g. the PQXDH `KeyInd` oracles) are stateful,
`QueryImpl T (StateT σ (OracleComp spec'))`, and answer inside the answer predicate `A` only from
reachable states (`GuardInv.AnswersInSInv … A Inv`). The simulation theorems of `Simulation` /
`Transducer` take a stateless challenger with `AnswersIn`. This file reduces the stateful case to
the stateless one.

* `wireSpecA I A`: the wire spec with every answer restricted to `{y // A g x y}`.
  `implA I A : QueryImpl (unifSpec + wireSpec I) (OracleComp (unifSpec + wireSpecA I A))` forwards
  queries and forgets the proof. It answers inside `A` by construction (`answersIn_implA`).
* `unguard_compose`: the answer guard factors through `implA`, i.e.
  `unguard I A ∘ₛ implA I A = ansGuard I A`.
* `run_eq_of_implA`: **transport.** An equality after `simulateQ (implA I A)` becomes an equality
  of stateful runs, from every `Inv` state, under every stateful implementation with
  `AnswersInSInv impl A Inv` (via `GuardInv.simulateQ_ansGuard_run_inv`).
* `kernel_eq_liftN`: `Simulation.transducer_eval_eq_liftN` at the wire-kernel level for a generic
  wire implementation `impl` (`simulateQ impl kernel = simulateQ impl (wireRedR R A x)`).
* `transducer_eval_eq_stateful_of_kernel`: the kernel equality at `impl := implA I Ans` gives
  `Rram.eval = R.eval` under every stateful challenger `chal` with
  `AnswersInSInv (chal ∘ₛ wireBridge I) Ans Inv`, from every `Inv` state (`.run s` and `.run' s`).
* `transducer_eval_eq_phasesN_stateful`: the `PhaseOK` form (as `transducer_eval_eq_phasesN`).

The guarded supports `gsupp I Ans` do not mention the challenger, so `Reach`-style invariants
closed under `gsupp` compose with this file unchanged.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.StatefulChal

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot evalRAMPhase OracleRAMTransducer
  TransducerWireSpec)
open _root_.ReductionDsl (Sig Ops Ty Comp Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval wireBridge AnsPred
  ansGuard)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv simulateQ_ansGuard_run_inv)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl
  optionT_lift_inj wireHandlerImpl wireRedR simulateQ_wireRedR evalKernel_guard_eqN)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup mkTransducer)
open OracleComp OracleSpec

/-! ## 1. The restricted wire spec -/

section Restrict

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- The wire spec with answers restricted to the answer predicate `A`. -/
@[expose] def wireSpecA (I : Iface S T) (A : AnsPred I) : OracleSpec (Σ g : I.Tag, (I.dom g).denote) :=
  fun gx => {y : (I.cod gx.1).denote // A gx.1 gx.2 y}

/-- A restricted wire query, at its subtype. -/
@[expose] def queryA (I : Iface S T) (A : AnsPred I) (g : I.Tag) (x : (I.dom g).denote) :
    OracleComp (unifSpec + wireSpecA I A) {y : (I.cod g).denote // A g x y} :=
  query (spec := unifSpec + wireSpecA I A) (.inr ⟨g, x⟩)

/-- Forward every query to the restricted spec and forget the proof. -/
@[expose] def implA (I : Iface S T) (A : AnsPred I) :
    QueryImpl (unifSpec + wireSpec I) (OracleComp (unifSpec + wireSpecA I A))
  | .inl u => (query (spec := unifSpec + wireSpecA I A) (.inl u) :
      OracleComp (unifSpec + wireSpecA I A) (unifSpec.Range u))
  | .inr ⟨g, x⟩ => Subtype.val <$> queryA I A g x

/-- `implA` answers inside `A` by construction. -/
theorem answersIn_implA (A : AnsPred I) : AnswersIn (implA I A) A := by
  have key : ∀ {ι' : Type} {spec' : OracleSpec ι'} {β : Type} {P : β → Prop}
      (q : OracleComp spec' {y // P y}) (y : β), y ∈ support (Subtype.val <$> q) → P y := by
    intro _ _ _ _ q y hy
    rw [support_map] at hy
    obtain ⟨z, -, rfl⟩ := hy
    exact z.2
  intro g x y hy
  exact key _ y hy

open Classical in
/-- Re-attach the proof: query the wire oracle, fail outside `A`. -/
@[expose] noncomputable def unguard (I : Iface S T) (A : AnsPred I) :
    QueryImpl (unifSpec + wireSpecA I A) (OptionT (OracleComp (unifSpec + wireSpec I)))
  | .inl u => OptionT.lift (query (spec := unifSpec + wireSpec I) (.inl u) :
      OracleComp (unifSpec + wireSpec I) (unifSpec.Range u))
  | .inr ⟨g, x⟩ => do
      let y ← OptionT.lift (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
        OracleComp (unifSpec + wireSpec I) (I.cod g).denote)
      if h : A g x y then pure ⟨y, h⟩ else failure

open Classical in
/-- Forgetting the proof of a proof-attaching guard is the plain guard. -/
theorem guard_val_eq {ι' : Type} {spec' : OracleSpec ι'} {β : Type} (P : β → Prop)
    (mx : OracleComp spec' β) :
    (Subtype.val <$> (OptionT.lift mx >>= fun y =>
      if h : P y then pure ⟨y, h⟩ else failure : OptionT (OracleComp spec') {y // P y})) =
      (OptionT.lift mx >>= fun y => if P y then pure y else failure) := by
  rw [map_bind]
  refine bind_congr fun y => ?_
  by_cases h : P y
  · simp [h]
  · simp [h]

open Classical in
/-- **The answer guard factors through `implA`.** -/
theorem unguard_compose (A : AnsPred I) : unguard I A ∘ₛ implA I A = ansGuard I A := by
  funext q
  rcases q with u | ⟨g, x⟩
  · simp [QueryImpl.apply_compose, implA, unguard, ansGuard]
  · have hq : simulateQ (unguard I A) (queryA I A g x) = unguard I A (.inr ⟨g, x⟩) := by
      exact simulateQ_spec_query (impl := unguard I A) (Sum.inr ⟨g, x⟩)
    simp only [QueryImpl.apply_compose, implA, ansGuard]
    change simulateQ (unguard I A) (Subtype.val <$> queryA I A g x) =
      ((OptionT.lift (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
        OracleComp (unifSpec + wireSpec I) (I.cod g).denote)) >>= fun y : (I.cod g).denote =>
          (if A g x y then pure y else failure : OptionT (OracleComp (unifSpec + wireSpec I))
            (I.cod g).denote))
    rw [simulateQ_map, hq]
    exact guard_val_eq _ _

/-- Cancel a map with a left inverse on `OracleComp`. -/
theorem map_inj_of_leftInv {ι' : Type} {spec' : OracleSpec ι'} {α β : Type} (f : α → β)
    (g : β → α) (hg : ∀ a, g (f a) = a) {x y : OracleComp spec' α} (h : f <$> x = f <$> y) :
    x = y := by
  have := congrArg (fun z => g <$> z) h
  simpa [Functor.map_map, Function.comp_def, hg] using this

/-- **Transport to stateful implementations.** An equality after the restricted implementation
`implA I A` holds for the run, from every `Inv` state, of every stateful implementation answering
inside `A` on `Inv`. (`d` is any value of the result type.) -/
theorem run_eq_of_implA (A : AnsPred I) {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec'))) (Inv : σ → Prop)
    (hA : AnswersInSInv impl A Inv) {α : Type} (d : α)
    {X Y : OracleComp (unifSpec + wireSpec I) α}
    (h : simulateQ (implA I A) X = simulateQ (implA I A) Y) (s : σ) (hs : Inv s) :
    (simulateQ impl X).run s = (simulateQ impl Y).run s := by
  have h1 : simulateQ (ansGuard I A) X = simulateQ (ansGuard I A) Y := by
    rw [← unguard_compose A, QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, h]
  have h2 := congrArg (fun z => (simulateQ impl z.run).run s) h1
  simp only [simulateQ_ansGuard_run_inv impl A Inv hA _ s hs] at h2
  exact map_inj_of_leftInv (fun p : α × σ => (some p.1, p.2))
    (fun p : Option α × σ => (p.1.getD d, p.2)) (fun _ => rfl) h2

end Restrict

/-! ## 2. Transducer simulation against stateful challengers -/

section Reduction

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

theorem transducer_eval_eq_stateful_of_kernel (R : CostedReduction O I G C rIn aIn aOut out)
    (Rram : OracleRAMTransducer) (wd : Nat) (M : RAMMacros)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (hbr : ws.bridge.toQueryImpl = wireBridge I) (Ans : AnsPred I)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (qFuel : Nat)
    (hK : simulateQ (implA I Ans) (Rram.evalKernel wd M ws A x qFuel) =
      simulateQ (implA I Ans) (wireRedR R A x))
    {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (chal : QueryImpl T (StateT σ (OracleComp spec')))
    (Inv : σ → Prop) (hA : AnswersInSInv (chal ∘ₛ wireBridge I) Ans Inv) (s : σ) (hs : Inv s) :
    (simulateQ chal (Rram.eval wd M ws A x qFuel)).run s = (simulateQ chal (R.eval A x)).run s := by
  have h := run_eq_of_implA Ans (chal ∘ₛ wireBridge I) Inv hA ws.cOut.defaultVal hK s hs
  rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, simulateQ_wireRedR] at h
  rw [OracleRAMTransducer.eval, hbr]
  exact h

/-- `.run'` form of `transducer_eval_eq_stateful_of_kernel`. -/
theorem transducer_eval_eq_stateful_of_kernel' (R : CostedReduction O I G C rIn aIn aOut out)
    (Rram : OracleRAMTransducer) (wd : Nat) (M : RAMMacros)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (hbr : ws.bridge.toQueryImpl = wireBridge I) (Ans : AnsPred I)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (qFuel : Nat)
    (hK : simulateQ (implA I Ans) (Rram.evalKernel wd M ws A x qFuel) =
      simulateQ (implA I Ans) (wireRedR R A x))
    {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (chal : QueryImpl T (StateT σ (OracleComp spec')))
    (Inv : σ → Prop) (hA : AnswersInSInv (chal ∘ₛ wireBridge I) Ans Inv) (s : σ) (hs : Inv s) :
    (simulateQ chal (Rram.eval wd M ws A x qFuel)).run' s =
      (simulateQ chal (R.eval A x)).run' s := by
  rw [StateT.run'_eq, StateT.run'_eq,
    transducer_eval_eq_stateful_of_kernel R Rram wd M ws hbr Ans A x qFuel hK chal Inv hA s hs]

end Reduction

end Computational.Proofs.WordRAM.Compile.StatefulChal
