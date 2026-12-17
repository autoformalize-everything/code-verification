/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase -- proof-setup: allow-public-import

/-! # `CoinSimEquiv` soundness for `compilePureTwoStageRed` -/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open ReductionDsl (Sig Ty Ops Iface GameCodec TwoStageCostedReduction Mid runFuel)

namespace Computational.Proofs.ReductionDsl.FsAtomicMacros

section PureMacro

open Computational.Proofs.ReductionDsl.MacroLift (mapTy toVal)
open CryptoVerification.LibsignalSession (evalTwoStage1)

theorem compilePureTwoStageRed_coinSimEquiv {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι κ : Type} {T : OracleSpec.{0, 0} ι} {G : OracleSpec.{0, 0} κ}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    {C₁ : GameCodec S₁ G} (C₂ : GameCodec S₂ G)
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {rIn₁ : Ty S₁}
    (R : TwoStageCostedReduction O₁ I₁ G C₁ rIn₁ .unit .bool .unit .unit .bool)
    (hQ : mapTy M.baseTy C₁.Q = C₂.Q) (hR : mapTy M.baseTy C₁.R = C₂.R)
    (hFwdU : ∀ n, I₂.fwdU n = I₁.fwdU n)
    (hOp : ∀ o x,
      (M.opMacro o).eval (.cons (toVal M.baseTy M.toDen (O₁.dom o) x) .nil) =
        toVal M.baseTy M.toDen (O₁.cod o) (O₁.eval o x))
    (hSamp : ∀ s x,
      CoinSimEquiv I₂.fwdU
        ((M.sampMacro s).eval (.cons (toVal M.baseTy M.toDen (I₁.smp.sDom s) x) .nil))
        (toVal M.baseTy M.toDen (I₁.smp.sTy s) <$> I₁.liftP (I₁.smp.samp s x)))
    (hQuery : ∀ g x,
      CoinSimEquiv I₂.fwdU
        ((M.queryMacro g).eval (.cons (toVal M.baseTy M.toDen (I₁.dom g) x) .nil))
        (toVal M.baseTy M.toDen (I₁.cod g) <$>
          (I₁.dec g x <$> (liftM (T.query (I₁.enc g x)) : OracleComp T _))))
    (hQenc : ∀ t : κ, C₂.qenc t = hQ ▸ toVal M.baseTy M.toDen C₁.Q (C₁.qenc t))
    (hRdec : ∀ (t : κ) (r₁ : C₁.R.denote),
      C₂.rdec t (hR ▸ toVal M.baseTy M.toDen C₁.R r₁) = C₁.rdec t r₁)
    (fuel : ℕ) (dflt : Bool)
    (A : Unit → OracleComp (unifSpec + G) Bool) (x : rIn₁.denote) :
    CoinSimEquiv I₂.fwdU
      (evalTwoStage1 (compilePureTwoStageRed C₂ M R hQ hR) fuel dflt A
        (toVal M.baseTy M.toDen rIn₁ x))
      (evalTwoStage1 (S := S₁) R fuel dflt A x) := by
  rcases C₂ with ⟨Q₂, R₂, qenc₂, rdec₂, cc₂⟩
  dsimp only at hQ hR; subst hQ hR; dsimp only at hQenc hRdec
  let C₂' : GameCodec S₂ G := ⟨mapTy M.baseTy C₁.Q, mapTy M.baseTy C₁.R, qenc₂, rdec₂, cc₂⟩
  let R₂' := compilePureTwoStageRed C₂' M R rfl rfl
  let toV := toVal M.baseTy M.toDen
  have hcc := fun {Γ t} c ρ => compilePureComp_coinSimEquiv M hOp hSamp hQuery (Γ := Γ) (t := t) c ρ
  have hstep : ∀ {α β γ} {ma : OracleComp T α} {mb : OracleComp T β} {f : β → α}
      {ka : α → OracleComp T γ} {kb : β → OracleComp T γ},
      CoinSimEquiv I₂.fwdU ma (f <$> mb) →
      (∀ y, CoinSimEquiv I₂.fwdU (ka (f y)) (kb y)) →
      CoinSimEquiv I₂.fwdU (ma >>= ka) (mb >>= kb) :=
    fun h hk => (h.bind fun _ => .refl _).trans (by rw [bind_map_left]; exact (CoinSimEquiv.refl _).bind hk)
  have hRun1 : ∀ {α : Type} (d0 : α) (oa : OracleComp (unifSpec + G) α) (f : ℕ) (s₁ : R.σ.denote),
      CoinSimEquiv I₂.fwdU
        (R₂'.run1 d0 oa f (toV R.σ s₁))
        (compilePureTwoStageMid C₂' M R rfl rfl <$> R.run1 d0 oa f s₁) := by
    intro α d0 oa
    induction oa using OracleComp.inductionOn with
    | pure a =>
      intro f s₁
      exact .of_eq (by
        simp [TwoStageCostedReduction.run1, construct_pure, compilePureTwoStageMid, toV])
    | query_bind q mx ih =>
      intro f s₁
      rcases q with n | t
      · simp only [TwoStageCostedReduction.run1, construct_query_bind, hFwdU n, map_bind]
        exact (CoinSimEquiv.refl _).bind fun u => ih u f s₁
      · cases f with
        | zero =>
          exact .of_eq (by
            simp [TwoStageCostedReduction.run1, construct_query_bind, compilePureTwoStageMid, toV])
        | succ f =>
          simp only [TwoStageCostedReduction.run1, construct_query_bind, map_bind]
          dsimp only [R₂', C₂', compilePureTwoStageRed, castHandlePre]; rw [hQenc t]
          refine hstep (hcc R.handlePre (.cons s₁ (.cons (C₁.qenc t) .nil))) fun res => ?_
          rcases res with ⟨v₁, s₁'⟩ | ⟨c₁, p₁, s₁'⟩
          · dsimp only [Sum.map, Sum.elim, Function.comp_def, toV, toVal]
            rw [hRdec t v₁]; exact ih (C₁.rdec t v₁) f s₁'
          · exact .of_eq (by dsimp [toV, toVal]; erw [map_pure]; rfl)
  have hRunFuel : ∀ {α : Type} (d0 : α) (oa : OracleComp (unifSpec + G) α) (f : ℕ)
      (s₁ : R.σ.denote),
      CoinSimEquiv I₂.fwdU
        (runFuel (C := C₂') R₂'.handlePost d0 oa f (toV R.σ s₁))
        (Prod.map id (toV R.σ) <$> runFuel (C := C₁) R.handlePost d0 oa f s₁) := by
    intro α d0 oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro f s₁; exact .of_eq (by simp [runFuel, construct_pure, Prod.map])
    | query_bind q mx ih =>
      intro f s₁
      rcases q with n | t
      · simp only [runFuel, construct_query_bind, hFwdU n, map_bind]
        exact (CoinSimEquiv.refl _).bind fun u => ih u f s₁
      · cases f with
        | zero => exact .of_eq (by simp [runFuel, construct_query_bind, Prod.map])
        | succ f =>
          simp only [runFuel, construct_query_bind, map_bind]
          dsimp only [R₂', C₂', compilePureTwoStageRed, castHandle]; rw [hQenc t]
          refine hstep (hcc R.handlePost (.cons s₁ (.cons (C₁.qenc t) .nil))) fun ⟨v₁, s₁'⟩ => ?_
          dsimp only [toV, toVal]; rw [hRdec t v₁]; exact ih (C₁.rdec t v₁) f s₁'
  have hFin : ∀ (b : Bool) (s₁ : R.σ.denote),
      CoinSimEquiv I₂.fwdU
        (R₂'.finish.eval (.cons (toV R.σ s₁) (.cons b (.cons () .nil))))
        (R.finish.eval (.cons s₁ (.cons b (.cons () .nil)))) := fun b s₁ =>
    (hcc R.finish (.cons s₁ (.cons b (.cons () .nil)))).trans
      (.of_eq (show id <$> _ = _ from id_map _))
  have hEval1 :
      CoinSimEquiv I₂.fwdU
        (R₂'.eval1 A (toV rIn₁ x) fuel dflt)
        (Prod.map id (compilePureTwoStageMid C₂' M R rfl rfl) <$> R.eval1 A x fuel dflt) := by
    simp only [TwoStageCostedReduction.eval1, map_bind]
    refine hstep (hcc R.init (.cons x .nil)) fun ⟨a, s₁⟩ => ?_
    dsimp only [toV, toVal]
    refine hstep (hRun1 dflt (A a) fuel s₁) fun m => ?_
    cases m with
    | done b s₁' =>
      dsimp only [compilePureTwoStageMid]; simp only [map_bind]
      refine hstep (hcc R.chDone (.cons s₁' (.cons b .nil))) fun _ =>
        .of_eq (by simp [toVal, compilePureTwoStageMid])
    | paused t c₁ p₁ s₁' k => exact .of_eq (by simp [compilePureTwoStageMid])
  have hEval2 : ∀ m : Mid G Bool R.π.denote R.σ.denote Unit,
      CoinSimEquiv I₂.fwdU
        (R₂'.eval2 (compilePureTwoStageMid C₂' M R rfl rfl m) () fuel dflt)
        (R.eval2 m () fuel dflt) := by
    intro m; cases m with
    | done b s₁ =>
      simp only [TwoStageCostedReduction.eval2, compilePureTwoStageMid, pure_bind]
      exact hFin b s₁
    | paused t c₁ p₁ s₁ k =>
      simp only [TwoStageCostedReduction.eval2, compilePureTwoStageMid]
      refine hstep (hcc R.resume (.cons s₁ (.cons p₁ (.cons () .nil)))) fun ⟨v₁, s₁'⟩ => ?_
      dsimp only [toV, toVal]
      rw [show C₂'.rdec t (toV C₁.R v₁) = C₁.rdec t v₁ from hRdec t v₁]
      exact hstep (hRunFuel dflt (k (C₁.rdec t v₁)) fuel s₁') fun ⟨b, s₁''⟩ => hFin b s₁''
  change CoinSimEquiv I₂.fwdU (evalTwoStage1 R₂' fuel dflt A (toV rIn₁ x)) _
  simp only [evalTwoStage1]
  exact hstep hEval1 fun ⟨_, m⟩ => hEval2 m

end PureMacro

end Computational.Proofs.ReductionDsl.FsAtomicMacros
