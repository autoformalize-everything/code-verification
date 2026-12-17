/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.QueryCapTransfer  -- proof-setup: allow-public-import

/-!
# Two-stage query-budget caps (`QueryCapTransfer2`, L5)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.QueryCapTransfer2

open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec RAMMacros RAMSnapshot TwoStageWireSpec capQ)
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec TwoStageCostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireBridge AnsPred ansGuard)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv simulateQ_ansGuard_run_inv)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA answersIn_implA unguard
  unguard_compose run_eq_of_implA)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.TwoStage (simulateQ_wireEval1 simulateQ_wireEval2
  optionT_lift_inj')
open Computational.Proofs.WordRAM.Compile.CompileSim2 (simOpt support_simulateQ_opt_subset
  AnswersInOpt answersInOpt_liftImpl AllGameQueries compileRed2B RedHoles2NYB
  compileRed2B_eval1Kernel_coup_optNQ compileRed2B_eval2_eq_atQY)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (capChal simulateQ_capQ capQ_eq_self
  simulateQ_capQ_eq_of_stateful answersInSInv_capChal)

section Transport

theorem simOpt_map' {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (so : QueryImpl spec₁ (OptionT (OracleComp spec₂))) {α β : Type} (f : α → β)
    (J : OptionT (OracleComp spec₁) α) :
    f <$> simOpt so J = simOpt so (f <$> J) := by
  apply OptionT.ext
  simp only [simOpt, OptionT.run_map, OptionT.run_mk, simulateQ_map, Functor.map_map]
  congr 1; funext o; rcases o with _ | (_ | _) <;> rfl

theorem simOpt_lift' {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (so : QueryImpl spec₁ (OptionT (OracleComp spec₂))) {α : Type} (X : OracleComp spec₁ α) :
    simOpt so (OptionT.lift X) = simulateQ so X := by
  apply OptionT.ext
  have hrl : (OptionT.lift X).run = some <$> X := by simp [OptionT.run_lift, map_eq_bind_pure_comp]
  rw [simOpt, OptionT.run_mk, hrl, simulateQ_map, OptionT.run_map, Functor.map_map]
  conv_rhs => rw [← id_map (simulateQ so X).run]
  congr 1; funext o; cases o <;> rfl

theorem mem_support_simOpt' {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (so : QueryImpl spec₁ (OptionT (OracleComp spec₂))) {α : Type}
    (J : OptionT (OracleComp spec₁) α) {p : α}
    (hp : some p ∈ support (simOpt so J).run) : some p ∈ support J.run := by
  simp only [simOpt, OptionT.run_mk, support_map, Set.mem_image] at hp
  obtain ⟨oo, hoo, hjoin⟩ := hp
  rcases oo with _ | (_ | p') <;> simp [Option.join] at hjoin
  subst hjoin; exact support_simulateQ_opt_subset so J.run hoo

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Shared stateful coupling witness extracted from a `Coup` under `liftImpl (implA I A)`. -/
theorem coup_implA_witness (A : AnsPred I) {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec'))) (Inv : σ → Prop)
    (hA : AnswersInSInv impl A Inv) {α β : Type} {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + wireSpec I) α} {Y : OracleComp (unifSpec + wireSpec I) β}
    (hC : Coup Rel (simulateQ (liftImpl (implA I A)) X) (simulateQ (liftImpl (implA I A)) Y))
    (s : σ) (hs : Inv s) :
    ∃ Z : OracleComp spec' (Option (α × β) × σ),
      ((fun z => (z.1.map Prod.fst, z.2)) <$> Z =
        (fun p => (some p.1, p.2)) <$> (simulateQ impl X).run s) ∧
      ((fun z => (z.1.map Prod.snd, z.2)) <$> Z =
        (fun p => (some p.1, p.2)) <$> (simulateQ impl Y).run s) ∧
      (∀ z ∈ support Z, ∃ a b, z.1 = some (a, b) ∧ Rel a b) := by
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hC
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hC
  let K : OracleComp (unifSpec + wireSpec I) (Option (α × β)) := (simOpt (unguard I A) J).run
  let Z := (simulateQ impl K).run s
  have hZ : ∀ {δ : Type} (pr : α × β → δ) (Z0 : OracleComp (unifSpec + wireSpec I) δ),
      pr <$> J = OptionT.lift (simulateQ (implA I A) Z0) →
      (fun z : Option (α × β) × σ => (z.1.map pr, z.2)) <$> Z =
        (fun p => (some p.1, p.2)) <$> (simulateQ impl Z0).run s := by
    intro δ pr Z0 hpr
    have h1 : pr <$> simOpt (unguard I A) J = simulateQ (ansGuard I A) Z0 := by
      rw [simOpt_map', hpr, simOpt_lift', ← QueryImpl.simulateQ_compose, unguard_compose]
    have h2 := congrArg OptionT.run h1; rw [OptionT.run_map] at h2
    have h := congrArg (fun z => (simulateQ impl z).run s) h2
    simp only [simulateQ_map, StateT.run_map] at h
    rw [h, simulateQ_ansGuard_run_inv impl A Inv hA _ s hs]
  have hZX := hZ Prod.fst X hJ1; have hZY := hZ Prod.snd Y hJ2
  refine ⟨Z, hZX, hZY, fun z hz => ?_⟩
  rcases hzo : z.1 with _ | ⟨a, b⟩
  · exfalso
    have hm : (z.1.map Prod.fst, z.2) ∈
        support ((fun z : Option (α × β) × σ => (z.1.map Prod.fst, z.2)) <$> Z) := by
      rw [support_map]; exact Set.mem_image_of_mem _ hz
    rw [hZX, support_map] at hm; obtain ⟨_, -, hp⟩ := hm; rw [hzo] at hp; simp at hp
  · have hzK : some (a, b) ∈ support K := by
      rw [← hzo]
      exact support_simulateQ_run'_subset (n := OracleComp spec') impl K s
        (by rw [StateT.run'_eq, support_map]; exact Set.mem_image_of_mem _ hz)
    exact ⟨a, b, rfl, hJR (a, b) (mem_support_simOpt' (unguard I A) J hzK)⟩

/-- **Coupling transport to stateful implementations.** -/
theorem bind_run'_eq_of_coup_implA (A : AnsPred I) {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec'))) (Inv : σ → Prop)
    (hA : AnswersInSInv impl A Inv) {α β γ : Type} {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + wireSpec I) α} {Y : OracleComp (unifSpec + wireSpec I) β}
    (hC : Coup Rel (simulateQ (liftImpl (implA I A)) X) (simulateQ (liftImpl (implA I A)) Y))
    (s : σ) (hs : Inv s) (f : α → OracleComp spec' γ) (g : β → OracleComp spec' γ)
    (hfg : ∀ a b, Rel a b → f a = g b) :
    (simulateQ impl X).run' s >>= f = (simulateQ impl Y).run' s >>= g := by
  obtain ⟨Z, hZX, hZY, hZR⟩ := coup_implA_witness A impl Inv hA hC s hs
  let D : OracleComp spec' γ := (simulateQ impl X).run' s >>= f
  have hrw : ∀ {δ : Type} (Z0 : OracleComp (unifSpec + wireSpec I) δ) (h : δ → OracleComp spec' γ),
      (simulateQ impl Z0).run' s >>= h =
        ((fun p => (some p.1, p.2)) <$> (simulateQ impl Z0).run s) >>=
          fun o : Option δ × σ => o.1.elim D h := fun _ _ => by
    rw [StateT.run'_eq, bind_map_left, bind_map_left]; rfl
  rw [hrw X f, hrw Y g, ← hZX, ← hZY, bind_map_left, bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun z hz => ?_
  obtain ⟨a, b, hzo, hrel⟩ := hZR z hz; simp only [hzo, Option.map_some, Option.elim_some]
  exact hfg a b hrel

end Transport

section TwoStage

theorem compileRed2B_capQ_game_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} {k : ℕ}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {YOK : rIn2.denote → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote)
    (h : RedHoles2NYB B w M enc A Q_in YOK E EC R rc ws Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (hbr₁ : ws.bridge₁.toQueryImpl = wireBridge I) (hbr₂ : ws.bridge₂.toQueryImpl = wireBridge I)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, AllGameQueries Q_in (Adv a))
    {ι' : Type} {spec' : OracleSpec ι'} (impl : QueryImpl T (OracleComp spec'))
    (ps : Fin k → ι → Bool) (b₁ b₂ : Fin k → ℕ) (d : (i : ι) → T i)
    (hd : ∀ g x, A g x (I.dec g x (d (I.enc g x))))
    (himpl : ∀ g x u, u ∈ support (impl (I.enc g x)) → A g x (I.dec g x u))
    (hY₁ : ∀ j, IsQueryBoundP (R.eval1 Adv x q₁ ws.cAOut.defaultVal)
      (fun i => ps j i = true) (b₁ j))
    (hY₂ : ∀ m y, YOK y → ∀ j, IsQueryBoundP (R.eval2 m y q₂ ws.cAOut.defaultVal)
      (fun i => ps j i = true) (b₂ j))
    {β : Type} (Φ : ch.denote → (rIn2.denote → OracleComp T out.denote) → OracleComp spec' β)
    (hΦ : ∀ c f g, (∀ y, YOK y → simulateQ impl (f y) = simulateQ impl (g y)) → Φ c f = Φ c g) :
    (simulateQ impl (capQ ps b₁ d ((compileRed2B B w E EC R rc).eval1 w M ws Adv x q₁)) >>= fun o =>
        Φ o.1 fun y => capQ ps b₂ d ((compileRed2B B w E EC R rc).eval2 w M ws o.2 y q₂)) =
      (simulateQ impl (R.eval1 Adv x q₁ ws.cAOut.defaultVal) >>= fun o =>
        Φ o.1 fun y => R.eval2 o.2 y q₂ ws.cAOut.defaultVal) := by
  have hA := answersInSInv_capChal ps d impl A hd himpl
  have hAimpl : AnswersInOpt (liftImpl (implA I A)) A :=
    answersInOpt_liftImpl _ A (answersIn_implA A)
  have hL : simulateQ impl (capQ ps b₁ d ((compileRed2B B w E EC R rc).eval1 w M ws Adv x q₁)) =
      (simulateQ (capChal ps d impl ∘ₛ wireBridge I)
        ((compileRed2B B w E EC R rc).eval1Kernel w M ws Adv x q₁)).run' b₁ := by
    rw [simulateQ_capQ, QueryImpl.simulateQ_compose]
    change (simulateQ (capChal ps d impl) (simulateQ ws.bridge₁.toQueryImpl
      ((compileRed2B B w E EC R rc).eval1Kernel w M ws Adv x q₁))).run' b₁ = _
    rw [hbr₁]
  have hR : simulateQ impl (R.eval1 Adv x q₁ ws.cAOut.defaultVal) =
      (simulateQ (capChal ps d impl ∘ₛ wireBridge I)
        (Computational.Proofs.WordRAM.Compile.TwoStage.wireEval1 R Adv x q₁
          ws.cAOut.defaultVal)).run' b₁ := by
    conv_lhs => rw [← capQ_eq_self ps b₁ d _ hY₁]
    rw [simulateQ_capQ, QueryImpl.simulateQ_compose, simulateQ_wireEval1]
  rw [hL, hR]
  refine bind_run'_eq_of_coup_implA A _ (fun _ => True) hA
    (compileRed2B_eval1Kernel_coup_optNQ R rc ws Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x h hB hw
      (liftImpl (implA I A)) hAimpl Adv hAdv) b₁ trivial _ _ fun p q hpq => ?_
  rw [hpq.1]; refine hΦ q.1 _ _ fun y hy => ?_
  refine simulateQ_capQ_eq_of_stateful ps b₂ d impl _ _ ?_ (hY₂ q.2 y hy)
  have hK0 := (compileRed2B_eval2_eq_atQY R rc ws Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x h hB
    hw hbr₂ (liftImpl (implA I A)) hAimpl p.2 q.2 hpq.2 y hy).eq
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hK0
  have hRun := run_eq_of_implA A (capChal ps d impl ∘ₛ wireBridge I) (fun _ => True) hA
    ws.cOut.defaultVal (optionT_lift_inj' hK0) b₂ trivial
  rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, simulateQ_wireEval2] at hRun
  change (simulateQ (capChal ps d impl) (simulateQ ws.bridge₂.toQueryImpl
    ((compileRed2B B w E EC R rc).eval2Kernel w M ws p.2 y q₂))).run b₂ = _
  rwa [hbr₂]

end TwoStage

end Computational.Proofs.WordRAM.Form1.QueryCapTransfer2
