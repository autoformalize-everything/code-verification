/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import
public import VCVio.EvalDist.EvalDistEq  -- proof-setup: allow-public-import

/-! # Sampler re-implementation (`reSampC`): distribution transfer (`ReSampDist`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.ReSampDist

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface CostedReduction TwoStageCostedReduction
  GameCodec Mid iterM findML anyML mapML consumeFirstML foldML handlerImpl runFuel)
open ReSamp (SampFn reSampC reSampR reSampR2)

section Generic
variable {ι' : Type} {T' : OracleSpec ι'}

/-- Under `impl`, every coin forwarded by `coin` is a uniform draw leaving the state alone. -/
@[expose] def CoinUnif (coin : QueryImpl unifSpec (OracleComp T')) {σ : Type}
    (impl : QueryImpl T' (StateT σ ProbComp)) : Prop :=
  ∀ (n : ℕ) (s : σ), (simulateQ impl (coin n)).run s =ᵈ ((fun u => (u, s)) <$> $[0..n])

/-- Equality in distribution under every `CoinUnif` stateful implementation, from every state. -/
@[expose] def DEqS (coin : QueryImpl unifSpec (OracleComp T')) {α : Type}
    (a b : OracleComp T' α) : Prop :=
  ∀ (σ : Type) (impl : QueryImpl T' (StateT σ ProbComp)), CoinUnif coin impl →
    ∀ s : σ, (simulateQ impl a).run s =ᵈ (simulateQ impl b).run s

variable {coin : QueryImpl unifSpec (OracleComp T')}

theorem DEqS.refl {α : Type} (a : OracleComp T' α) : DEqS coin a a := fun _ _ _ _ => EvalDistEq.refl _
theorem DEqS.symm {α : Type} {a b : OracleComp T' α} (h : DEqS coin a b) : DEqS coin b a :=
  fun σ impl hc s => (h σ impl hc s).symm
theorem DEqS.trans {α : Type} {a b c : OracleComp T' α} (h₁ : DEqS coin a b) (h₂ : DEqS coin b c) :
    DEqS coin a c := fun σ impl hc s => (h₁ σ impl hc s).trans (h₂ σ impl hc s)

theorem DEqS.bind {α β : Type} {a b : OracleComp T' α} {f g : α → OracleComp T' β}
    (h : DEqS coin a b) (hfg : ∀ x, DEqS coin (f x) (g x)) : DEqS coin (a >>= f) (b >>= g) :=
  fun σ impl hc s => by
    simp only [simulateQ_bind, StateT.run_bind]
    exact EvalDistEq.bind (h σ impl hc s) fun p => hfg p.1 σ impl hc p.2

theorem DEqS.map {α β : Type} {a b : OracleComp T' α} (h : DEqS coin a b) (f : α → β) :
    DEqS coin (f <$> a) (f <$> b) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]; exact h.bind fun _ => DEqS.refl _

theorem sim_coin {σ : Type} {impl : QueryImpl T' (StateT σ ProbComp)} (hc : CoinUnif coin impl)
    {α : Type} (p : ProbComp α) (s : σ) :
    (simulateQ impl (simulateQ coin p)).run s =ᵈ ((fun x => (x, s)) <$> p) := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure _ => simp
  | query_bind t _ ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    refine (EvalDistEq.bind (hc t s) fun p => ih p.1 p.2).trans ?_
    simp only [map_bind, bind_map_left, ProbComp.uniformFin_def]; exact EvalDistEq.refl _

theorem DEqS.simCoin {α : Type} {p q : ProbComp α} (h : p =ᵈ q) :
    DEqS coin (simulateQ coin p) (simulateQ coin q) := fun _ _ hc s =>
  (sim_coin hc p s).trans ((h.map _).trans (sim_coin hc q s).symm)

theorem DEqS.iterM {α : Type} {f g : α → OracleComp T' α} (h : ∀ a, DEqS coin (f a) (g a)) :
    ∀ (n : ℕ) (a : α), DEqS coin (iterM f n a) (iterM g n a)
  | 0, _ => DEqS.refl _
  | n + 1, a => (h a).bind fun b => DEqS.iterM h n b

theorem DEqS.findML {α : Type} {p q : α → OracleComp T' Bool} (h : ∀ a, DEqS coin (p a) (q a)) :
    ∀ l : List α, DEqS coin (findML p l) (findML q l)
  | [] => DEqS.refl _
  | x :: xs => (h x).bind fun | false => DEqS.findML h xs | true => DEqS.refl _

theorem DEqS.anyML {α : Type} {p q : α → OracleComp T' Bool} (h : ∀ a, DEqS coin (p a) (q a)) :
    ∀ l : List α, DEqS coin (anyML p l) (anyML q l)
  | [] => DEqS.refl _
  | x :: xs => (h x).bind fun | false => DEqS.anyML h xs | true => DEqS.refl _

theorem DEqS.mapML {α β : Type} {f g : α → OracleComp T' β} (h : ∀ a, DEqS coin (f a) (g a)) :
    ∀ l : List α, DEqS coin (mapML f l) (mapML g l)
  | [] => DEqS.refl _
  | x :: xs => (h x).bind fun _ => (DEqS.mapML h xs).bind fun _ => DEqS.refl _

theorem DEqS.consumeFirstML {α : Type} {p q : α → OracleComp T' Bool} (mark : α → α)
    (h : ∀ a, DEqS coin (p a) (q a)) :
    ∀ l : List α, DEqS coin (consumeFirstML p mark l) (consumeFirstML q mark l)
  | [] => DEqS.refl _
  | x :: xs => (h x).bind fun | false => (DEqS.consumeFirstML mark h xs).bind fun _ => DEqS.refl _ | true => DEqS.refl _

theorem DEqS.foldML {α β : Type} {f g : α → β → OracleComp T' β}
    (h : ∀ a b, DEqS coin (f a b) (g a b)) :
    ∀ (b : β) (l : List α), DEqS coin (foldML f b l) (foldML g b l)
  | _, [] => DEqS.refl _
  | b, x :: xs => (h x b).bind fun b' => DEqS.foldML h b' xs

@[expose] def liftImpl (impl : QueryImpl T' ProbComp) : QueryImpl T' (StateT Unit ProbComp) :=
  fun q => (StateT.lift (impl q) : StateT Unit ProbComp _)

theorem run_liftImpl (impl : QueryImpl T' ProbComp) {α : Type} (a : OracleComp T' α) (s : Unit) :
    (simulateQ (liftImpl impl) a).run s = (fun x => (x, s)) <$> simulateQ impl a := by
  induction a using OracleComp.inductionOn generalizing s with
  | pure _ => simp
  | query_bind _ _ ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, liftImpl, StateT.run_lift,
      bind_assoc, pure_bind, ih, map_bind]

theorem DEqS.probComp {α : Type} {a b : OracleComp T' α} (h : DEqS coin a b)
    (impl : QueryImpl T' ProbComp) (hc : ∀ n, simulateQ impl (coin n) =ᵈ $[0..n]) :
    simulateQ impl a =ᵈ simulateQ impl b := by
  have h' := h Unit (liftImpl impl) (fun n _ => by rw [run_liftImpl]; exact (hc n).map _) ()
  rw [run_liftImpl, run_liftImpl] at h'; simpa using h'.map Prod.fst

theorem DEqS.simulateQ_run {κ' : Type} {G' : OracleSpec κ'} {σ' : Type}
    {impl₁ impl₂ : QueryImpl G' (StateT σ' (OracleComp T'))}
    (h : ∀ q s, DEqS coin ((impl₁ q).run s) ((impl₂ q).run s)) {α : Type}
    (oa : OracleComp G' α) (s : σ') :
    DEqS coin ((simulateQ impl₁ oa).run s) ((simulateQ impl₂ oa).run s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure _ => exact DEqS.refl _
  | query_bind t _ ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    exact (h t s).bind fun p => ih p.1 p.2

end Generic

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} (f : SampFn I)

/-- DSL-level distribution transfer. -/
theorem eval_reSampC (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) (ρ : Env Γ) :
    DEqS (fun n => I.fwdU n) ((reSampC f c).eval ρ) (c.eval ρ) := by
  induction c with
  | ret _ | query _ _ => exact DEqS.refl _
  | sample s e => exact DEqS.simCoin (hf s (e.eval ρ))
  | bind _ _ ihc ihk => exact (ihc ρ).bind fun x => ihk (.cons x ρ)
  | ite _ _ _ ih1 ih2 => simp only [reSampC, Comp.eval]; split <;> [exact ih1 ρ; exact ih2 ρ]
  | caseOpt _ _ _ ih1 ih2 => simp only [reSampC, Comp.eval]; split <;> [exact ih1 ρ; exact ih2 _]
  | caseSum _ _ _ ih1 ih2 => simp only [reSampC, Comp.eval]; split <;> [exact ih1 _; exact ih2 _]
  | iter n e _ ih => exact DEqS.iterM (fun a => ih (.cons a ρ)) n (e.eval ρ)
  | findM _ _ _ ih => exact DEqS.findML (fun x => ih (.cons x ρ)) _
  | anyM _ _ _ ih => exact DEqS.anyML (fun x => ih (.cons x ρ)) _
  | mapM _ _ _ ih => exact DEqS.mapML (fun x => ih (.cons x ρ)) _
  | consumeFirstM _ _ _ _ ih => exact DEqS.consumeFirstML _ (fun x => ih (.cons x ρ)) _
  | foldM _ _ _ _ ih => exact DEqS.foldML (fun x acc => ih (.cons x (.cons acc ρ))) _ _

variable {κ : Type} {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out ch rIn2 : Ty S}

/-- Single-stage reduction distribution transfer. -/
theorem eval_reSampR (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (R : CostedReduction O I G C rIn aIn aOut out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    DEqS (fun n => I.fwdU n) ((reSampR f R).eval A x) (R.eval A x) :=
  (eval_reSampC f hf R.init _).bind fun ⟨a, s⟩ =>
    (DEqS.simulateQ_run (fun | .inl _, _ => DEqS.refl _ | .inr _, _ => (eval_reSampC f hf R.handle _).bind fun _ => DEqS.refl _)
      (A a) s).bind fun ⟨_, _⟩ => eval_reSampC f hf R.finish _

private theorem runFuel_reSampC (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) {σ : Ty S}
    (h : Comp O I [σ, C.Q] (.prod C.R σ)) {α : Type} (dflt : α)
    (oa : OracleComp (unifSpec + G) α) (fuel : ℕ) (s : σ.denote) :
    DEqS (fun n => I.fwdU n) (runFuel (C := C) (reSampC f h) dflt oa fuel s)
      (runFuel (C := C) h dflt oa fuel s) := by
  induction oa using OracleComp.inductionOn generalizing fuel s with
  | pure _ => exact DEqS.refl _
  | query_bind t _ ih =>
    rcases t with _ | _
    · exact (DEqS.refl _).bind fun u => ih u fuel s
    · cases fuel with
      | zero => exact DEqS.refl _
      | succ fuel => exact (eval_reSampC f hf h _).bind fun p => ih _ fuel p.2

/-- Two-stage reduction, stage 1. -/
theorem eval1_reSampR2 (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : ℕ)
    (dflt : aOut.denote) :
    DEqS (fun n => I.fwdU n) ((reSampR2 f R).eval1 A x fuel dflt) (R.eval1 A x fuel dflt) := by
  have hrun1 : ∀ {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) (fuel : ℕ) (s : R.σ.denote),
      DEqS (fun n => I.fwdU n) ((reSampR2 f R).run1 dflt oa fuel s) (R.run1 dflt oa fuel s) := by
    intro α dflt oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _; exact DEqS.refl _
    | query_bind t _ ih =>
      intro fuel s; rcases t with _ | _
      · exact (DEqS.refl _).bind fun u => ih u fuel s
      · cases fuel with
        | zero => exact DEqS.refl _
        | succ fuel => exact (eval_reSampC f hf R.handlePre _).bind fun
            | .inl ⟨_, s'⟩ => ih _ fuel s' | .inr _ => DEqS.refl _
  exact (eval_reSampC f hf R.init _).bind fun ⟨a, s⟩ => (hrun1 dflt (A a) fuel s).bind fun m => by
    rcases m with ⟨_, _⟩ | ⟨_, _, _, _, _⟩
    · exact (eval_reSampC f hf R.chDone _).bind fun _ => DEqS.refl _
    · exact DEqS.refl _

/-- Two-stage reduction, stage 2, from any stage-1 state. -/
theorem eval2_reSampR2 (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote) (fuel : ℕ)
    (dflt : aOut.denote) :
    DEqS (fun n => I.fwdU n) ((reSampR2 f R).eval2 m y fuel dflt) (R.eval2 m y fuel dflt) := by
  rcases m with ⟨_, _⟩ | ⟨_, _, _, _, _⟩
  · exact eval_reSampC f hf R.finish _
  · exact (eval_reSampC f hf R.resume _).bind fun ⟨_, s'⟩ =>
      (runFuel_reSampC f hf R.handlePost dflt _ fuel s').bind fun ⟨_, _⟩ => eval_reSampC f hf R.finish _

end Computational.Proofs.WordRAM.Compile.ReSampDist
