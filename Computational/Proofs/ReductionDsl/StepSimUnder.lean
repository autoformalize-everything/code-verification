/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.StepSimTwoStage -- proof-setup: allow-public-import

/-!
# Forgetful Simulation Modulo a Target Interpretation `φ`

Generalizes `StepSim.ForgetSim` and `StepSimTwoStage.TwoStageForgetSim` to step equalities modulo
`simulateQ φ`, delegating the core inductions to `StepSim` and `StepSimTwoStage`.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open ReductionDsl (Sig Ty Comp Ops Iface GameCodec Mid handlerImpl CostedReduction runFuel
  TwoStageCostedReduction)
open Computational.Proofs.ReductionDsl.StepSim (isGamePred bumpPred bind_congr_support
  mem_support_simulateQ simulateQ_handlerImpl_forget_phi)
open Computational.Proofs.ReductionDsl.StepSimTwoStage (forgetPreOut forgetMid MidSimInv
  twoStage_eval1_forget_phi twoStage_eval2_forget_phi)

namespace Computational.Proofs.ReductionDsl.StepSimUnder

/-- If `impl` absorbs `φ` pointwise, then `simulateQ impl ∘ simulateQ φ = simulateQ impl`. -/
theorem simulateQ_simulateQ_of_absorb {ι₁ : Type} {T₁ : OracleSpec.{0} ι₁}
    {m : Type → Type*} [Monad m] [LawfulMonad m]
    (φ : QueryImpl T₁ (OracleComp T₁)) (impl : QueryImpl T₁ m)
    (h : ∀ q, simulateQ impl (φ q) = impl q) {α : Type} (oa : OracleComp T₁ α) :
    simulateQ impl (simulateQ φ oa) = simulateQ impl oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih => simp only [simulateQ_bind, ih, simulateQ_spec_query, h]

section OneStage

variable {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
  {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out : Ty S}
  {ι' : Type} {T' : OracleSpec ι'} (φ : QueryImpl T (OracleComp T'))

/-- `simulateQ_handlerImpl_forget` with step equalities modulo `simulateQ φ`. -/
theorem simulateQ_handlerImpl_forget_under {σ' σ : Ty S}
    (h' : Comp O I [σ', C.Q] (.prod C.R σ')) (h : Comp O I [σ, C.Q] (.prod C.R σ))
    (forget : σ'.denote → σ.denote) {m : ℕ} (P : Fin m → κ → Prop) [∀ j, DecidablePred (P j)]
    (B : Fin m → ℕ) (Inv : (Fin m → ℕ) → σ'.denote → Prop)
    (hStep : ∀ (c : Fin m → ℕ) (s' : σ'.denote) (t : κ),
      (∀ j, c j ≤ B j) → (∀ j, P j t → c j + 1 ≤ B j) → Inv c s' →
      simulateQ φ (Prod.map id forget <$> h'.eval (.cons s' (.cons (C.qenc t) .nil))) =
        simulateQ φ (h.eval (.cons (forget s') (.cons (C.qenc t) .nil))) ∧
      ∀ p ∈ support (h'.eval (.cons s' (.cons (C.qenc t) .nil))), Inv (bumpPred P c t) p.2)
    {α : Type} (oa : OracleComp (unifSpec + G) α) :
    ∀ (c qRem : Fin m → ℕ),
      (∀ j, oa.IsQueryBoundP (isGamePred (G := G) (P j)) (qRem j)) →
      (∀ j, c j + qRem j ≤ B j) → ∀ (s' : σ'.denote), Inv c s' →
        simulateQ φ (Prod.map id forget <$> ((simulateQ (handlerImpl (C := C) h') oa).run s')) =
          simulateQ φ ((simulateQ (handlerImpl (C := C) h) oa).run (forget s')) ∧
        ∀ bs' ∈ support ((simulateQ (handlerImpl (C := C) h') oa).run s'),
          ∃ c', (∀ j, c' j ≤ B j) ∧ Inv c' bs'.2 :=
  simulateQ_handlerImpl_forget_phi φ h' h forget P B Inv hStep oa

/-- Step-simulation obligations modulo `simulateQ φ` for one-stage `CostedReduction`s. -/
structure ForgetSimUnder (R' R : CostedReduction O I G C rIn aIn aOut out)
    (forget : R'.σ.denote → R.σ.denote) {m : ℕ} (P : Fin m → κ → Prop) [∀ j, DecidablePred (P j)]
    (B : Fin m → ℕ) (x : rIn.denote) (Inv : (Fin m → ℕ) → R'.σ.denote → Prop) : Prop where
  hInit :
    simulateQ φ (Prod.map id forget <$> R'.init.eval (.cons x .nil)) =
      simulateQ φ (R.init.eval (.cons x .nil)) ∧
    ∀ as' ∈ support (R'.init.eval (.cons x .nil)), Inv 0 as'.2
  hHandle : ∀ (c : Fin m → ℕ) (s' : R'.σ.denote) (t : κ),
    (∀ j, c j ≤ B j) → (∀ j, P j t → c j + 1 ≤ B j) → Inv c s' →
    simulateQ φ (Prod.map id forget <$> R'.handle.eval (.cons s' (.cons (C.qenc t) .nil))) =
      simulateQ φ (R.handle.eval (.cons (forget s') (.cons (C.qenc t) .nil))) ∧
    ∀ p ∈ support (R'.handle.eval (.cons s' (.cons (C.qenc t) .nil))), Inv (bumpPred P c t) p.2
  hFinish : ∀ (c : Fin m → ℕ) (s' : R'.σ.denote) (b : aOut.denote),
    (∀ j, c j ≤ B j) → Inv c s' →
    simulateQ φ (R'.finish.eval (.cons s' (.cons b .nil))) =
      simulateQ φ (R.finish.eval (.cons (forget s') (.cons b .nil)))

/-- `ForgetSimUnder` yields `simulateQ φ (R'.eval A x) = simulateQ φ (R.eval A x)`. -/
theorem ForgetSimUnder.eval_eq {R' R : CostedReduction O I G C rIn aIn aOut out}
    {forget : R'.σ.denote → R.σ.denote} {m : ℕ} {P : Fin m → κ → Prop} [∀ j, DecidablePred (P j)]
    {B : Fin m → ℕ} {x : rIn.denote} {Inv : (Fin m → ℕ) → R'.σ.denote → Prop}
    (hSim : ForgetSimUnder φ R' R forget P B x Inv)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hA : ∀ a j, (A a).IsQueryBoundP (isGamePred (G := G) (P j)) (B j)) :
    simulateQ φ (R'.eval A x) = simulateQ φ (R.eval A x) := by
  unfold CostedReduction.eval CostedReduction.impl
  rw [simulateQ_bind, simulateQ_bind, ← hSim.hInit.1, simulateQ_map, bind_map_left]
  refine bind_congr_support _ _ _ fun as' has' => ?_
  have hRun := simulateQ_handlerImpl_forget_phi φ R'.handle R.handle forget P B Inv hSim.hHandle
    (A as'.1) 0 B (hA as'.1) (fun _ => by simp) as'.2 (hSim.hInit.2 as' (mem_support_simulateQ φ _ has'))
  dsimp only [Prod.map, id_eq]
  rw [simulateQ_bind, simulateQ_bind, ← hRun.1, simulateQ_map, bind_map_left]
  refine bind_congr_support _ _ _ fun bs' hbs' => ?_
  obtain ⟨c', hc', hInv'⟩ := hRun.2 bs' (mem_support_simulateQ φ _ hbs')
  exact hSim.hFinish c' bs'.2 bs'.1 hc' hInv'

/-- Challenger-level corollary: any `impl` absorbing `φ` sees equal one-stage evaluations. -/
theorem ForgetSimUnder.simulateQ_eval_eq {φ : QueryImpl T (OracleComp T)}
    {R' R : CostedReduction O I G C rIn aIn aOut out} {forget : R'.σ.denote → R.σ.denote}
    {m : ℕ} {P : Fin m → κ → Prop} [∀ j, DecidablePred (P j)] {B : Fin m → ℕ} {x : rIn.denote}
    {Inv : (Fin m → ℕ) → R'.σ.denote → Prop} (hSim : ForgetSimUnder φ R' R forget P B x Inv)
    {mm : Type → Type} [Monad mm] [LawfulMonad mm] (impl : QueryImpl T mm)
    (hAbs : ∀ q, simulateQ impl (φ q) = impl q)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hA : ∀ a j, (A a).IsQueryBoundP (isGamePred (G := G) (P j)) (B j)) :
    simulateQ impl (R'.eval A x) = simulateQ impl (R.eval A x) := by
  rw [← simulateQ_simulateQ_of_absorb φ impl hAbs (R'.eval A x),
    ← simulateQ_simulateQ_of_absorb φ impl hAbs (R.eval A x), hSim.eval_eq φ A hA]

end OneStage

section TwoStage

variable {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
  {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
  {ι' : Type} {T' : OracleSpec ι'} (φ : QueryImpl T (OracleComp T'))

/-- Step-simulation obligations modulo `simulateQ φ` for `TwoStageCostedReduction`s. -/
structure TwoStageForgetSimUnder (R' R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (forgetπ : R'.π.denote → R.π.denote) (forgetσ : R'.σ.denote → R.σ.denote)
    {m : ℕ} (P : Fin m → κ → Prop) [∀ j, DecidablePred (P j)] (B : Fin m → ℕ)
    (x : rIn.denote) (Inv : (Fin m → ℕ) → R'.σ.denote → Prop)
    (InvPause : (Fin m → ℕ) → R'.π.denote → R'.σ.denote → Prop) : Prop where
  hInit :
    simulateQ φ (Prod.map id forgetσ <$> R'.init.eval (.cons x .nil)) =
      simulateQ φ (R.init.eval (.cons x .nil)) ∧
    ∀ as' ∈ support (R'.init.eval (.cons x .nil)), Inv 0 as'.2
  hPre : ∀ (c : Fin m → ℕ) (s' : R'.σ.denote) (t : κ),
    (∀ j, c j ≤ B j) → (∀ j, P j t → c j + 1 ≤ B j) → Inv c s' →
    simulateQ φ (forgetPreOut forgetπ forgetσ <$>
        R'.handlePre.eval (.cons s' (.cons (C.qenc t) .nil))) =
      simulateQ φ (R.handlePre.eval (.cons (forgetσ s') (.cons (C.qenc t) .nil))) ∧
    (∀ v s'₁, .inl (v, s'₁) ∈ support (R'.handlePre.eval (.cons s' (.cons (C.qenc t) .nil))) →
      Inv (bumpPred P c t) s'₁) ∧
    (∀ c_out p' s'₁,
      .inr (c_out, p', s'₁) ∈ support (R'.handlePre.eval (.cons s' (.cons (C.qenc t) .nil))) →
      InvPause (bumpPred P c t) p' s'₁)
  hChDone : ∀ (c : Fin m → ℕ) (s' : R'.σ.denote) (b : aOut.denote),
    (∀ j, c j ≤ B j) → Inv c s' →
    simulateQ φ (R'.chDone.eval (.cons s' (.cons b .nil))) =
      simulateQ φ (R.chDone.eval (.cons (forgetσ s') (.cons b .nil)))
  hResume : ∀ (c : Fin m → ℕ) (p' : R'.π.denote) (s' : R'.σ.denote) (y : rIn2.denote),
    (∀ j, c j ≤ B j) → InvPause c p' s' →
    simulateQ φ (Prod.map id forgetσ <$> R'.resume.eval (.cons s' (.cons p' (.cons y .nil)))) =
      simulateQ φ (R.resume.eval (.cons (forgetσ s') (.cons (forgetπ p') (.cons y .nil)))) ∧
    ∀ vs' ∈ support (R'.resume.eval (.cons s' (.cons p' (.cons y .nil)))), Inv c vs'.2
  hPost : ∀ (c : Fin m → ℕ) (s' : R'.σ.denote) (t : κ),
    (∀ j, c j ≤ B j) → (∀ j, P j t → c j + 1 ≤ B j) → Inv c s' →
    simulateQ φ (Prod.map id forgetσ <$> R'.handlePost.eval (.cons s' (.cons (C.qenc t) .nil))) =
      simulateQ φ (R.handlePost.eval (.cons (forgetσ s') (.cons (C.qenc t) .nil))) ∧
    ∀ p ∈ support (R'.handlePost.eval (.cons s' (.cons (C.qenc t) .nil))), Inv (bumpPred P c t) p.2
  hFinish : ∀ (c : Fin m → ℕ) (s' : R'.σ.denote) (b : aOut.denote) (y : rIn2.denote),
    (∀ j, c j ≤ B j) → Inv c s' →
    simulateQ φ (R'.finish.eval (.cons s' (.cons b (.cons y .nil)))) =
      simulateQ φ (R.finish.eval (.cons (forgetσ s') (.cons b (.cons y .nil))))

variable {φ}

/-- Stage-1 `eval1` simulation modulo `φ`, with `MidSimInv` on the un-interpreted support. -/
theorem TwoStageForgetSimUnder.eval1_eq
    {R' R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out}
    {forgetπ : R'.π.denote → R.π.denote} {forgetσ : R'.σ.denote → R.σ.denote}
    {m : ℕ} {P : Fin m → κ → Prop} [∀ j, DecidablePred (P j)] {B : Fin m → ℕ} {x : rIn.denote}
    {Inv : (Fin m → ℕ) → R'.σ.denote → Prop}
    {InvPause : (Fin m → ℕ) → R'.π.denote → R'.σ.denote → Prop}
    (hSim : TwoStageForgetSimUnder φ R' R forgetπ forgetσ P B x Inv InvPause)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hA : ∀ a j, (A a).IsQueryBoundP (isGamePred (G := G) (P j)) (B j))
    (fuel1 : ℕ) (dflt : aOut.denote) :
    simulateQ φ (Prod.map id (forgetMid (G := G) forgetπ forgetσ) <$> R'.eval1 A x fuel1 dflt) =
      simulateQ φ (R.eval1 A x fuel1 dflt) ∧
    ∀ cm' ∈ support (R'.eval1 A x fuel1 dflt), MidSimInv P B Inv InvPause cm'.2 :=
  twoStage_eval1_forget_phi φ R' R forgetπ forgetσ P B x Inv InvPause
    hSim.hInit hSim.hPre hSim.hChDone A hA fuel1 dflt

/-- Stage-2 `eval2` simulation modulo `φ` from any `Mid` satisfying `MidSimInv`. -/
theorem TwoStageForgetSimUnder.eval2_eq
    {R' R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out}
    {forgetπ : R'.π.denote → R.π.denote} {forgetσ : R'.σ.denote → R.σ.denote}
    {m : ℕ} {P : Fin m → κ → Prop} [∀ j, DecidablePred (P j)] {B : Fin m → ℕ} {x : rIn.denote}
    {Inv : (Fin m → ℕ) → R'.σ.denote → Prop}
    {InvPause : (Fin m → ℕ) → R'.π.denote → R'.σ.denote → Prop}
    (hSim : TwoStageForgetSimUnder φ R' R forgetπ forgetσ P B x Inv InvPause)
    (m' : Mid G aOut.denote R'.π.denote R'.σ.denote ch.denote)
    (hm' : MidSimInv P B Inv InvPause m') (y : rIn2.denote) (fuel2 : ℕ) (dflt : aOut.denote) :
    simulateQ φ (R'.eval2 m' y fuel2 dflt) =
      simulateQ φ (R.eval2 (forgetMid (G := G) forgetπ forgetσ m') y fuel2 dflt) :=
  twoStage_eval2_forget_phi φ R' R forgetπ forgetσ P B Inv InvPause
    hSim.hResume hSim.hPost hSim.hFinish m' hm' y fuel2 dflt

/-- Two-stage experiment equality for every challenger `impl` absorbing `φ`. -/
theorem TwoStageForgetSimUnder.simulateQ_eval_bind_eq {φ : QueryImpl T (OracleComp T)}
    {ι'' : Type} {T'' : OracleSpec ι''} {β : Type} (impl : QueryImpl T (OracleComp T''))
    (hAbs : ∀ q, simulateQ impl (φ q) = impl q)
    {R' R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out}
    {forgetπ : R'.π.denote → R.π.denote} {forgetσ : R'.σ.denote → R.σ.denote}
    {m : ℕ} {P : Fin m → κ → Prop} [∀ j, DecidablePred (P j)] {B : Fin m → ℕ} {x : rIn.denote}
    {Inv : (Fin m → ℕ) → R'.σ.denote → Prop}
    {InvPause : (Fin m → ℕ) → R'.π.denote → R'.σ.denote → Prop}
    (hSim : TwoStageForgetSimUnder φ R' R forgetπ forgetσ P B x Inv InvPause)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hA : ∀ a j, (A a).IsQueryBoundP (isGamePred (G := G) (P j)) (B j))
    (fuel1 fuel2 : ℕ) (dflt : aOut.denote)
    (chall : ch.denote → (rIn2.denote → OracleComp T'' out.denote) → OracleComp T'' β) :
    (simulateQ impl (R'.eval1 A x fuel1 dflt) >>= fun cm =>
      chall cm.1 (fun y => simulateQ impl (R'.eval2 cm.2 y fuel2 dflt))) =
    (simulateQ impl (R.eval1 A x fuel1 dflt) >>= fun cm =>
      chall cm.1 (fun y => simulateQ impl (R.eval2 cm.2 y fuel2 dflt))) := by
  have h1 := hSim.eval1_eq A hA fuel1 dflt
  have hR : simulateQ impl (R.eval1 A x fuel1 dflt) =
      Prod.map id (forgetMid (G := G) forgetπ forgetσ) <$>
        simulateQ impl (R'.eval1 A x fuel1 dflt) := by
    rw [← simulateQ_simulateQ_of_absorb φ impl hAbs (R.eval1 A x fuel1 dflt),
      ← h1.1, simulateQ_simulateQ_of_absorb φ impl hAbs, simulateQ_map]
  rw [hR, bind_map_left]
  refine bind_congr_support _ _ _ fun cm' hcm' => ?_
  dsimp only [Prod.map, id_eq]; congr 1; funext y
  rw [← simulateQ_simulateQ_of_absorb φ impl hAbs (R'.eval2 cm'.2 y fuel2 dflt),
    hSim.eval2_eq cm'.2 (h1.2 cm' (mem_support_simulateQ impl _ hcm')) y fuel2 dflt,
    simulateQ_simulateQ_of_absorb φ impl hAbs]

end TwoStage

end Computational.Proofs.ReductionDsl.StepSimUnder
