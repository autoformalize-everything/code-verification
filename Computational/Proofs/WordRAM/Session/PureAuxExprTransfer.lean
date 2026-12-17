/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.PureAuxMacroLift  -- proof-setup: allow-public-import PureAuxBundle, compilePureAuxExpr and mapEnvAux appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import exprFitsW and exprWork appear in exported theorems

/-!
# Source → compiled transfer for `compilePureAuxExpr` (C8B)

**Not trusted.** For any `M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT` and source expression
`e : Expr O₁ Γ t` at `mapEnvAux M.fSort toDen aux ρ`, proves:
* **T1** `exprFitsW_compilePureAuxExpr` from source-level `srcFitsW w OpOK e ρ` + per-op `hOp`;
* **T2** `exprWork_compilePureAuxExpr` with macro-induced per-op weight `macroWork`.
-/

public section

set_option autoImplicit false

open _root_.ReductionDsl (Env Expr Ops Sig Ty Var)
open _root_.MainSecurity (Fits)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX foldrX)
open Computational.Proofs.ReductionDsl.MacroLift (get_auxVar mapEnvAux toVal)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callPureMacroAux
  compilePureAuxExpr compilePureAuxExpr_eval)
open Computational.Proofs.WordRAM.Compile.Interface (exprFitsW)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (exprFitsW_renameM exprWork_renameM)

namespace Computational.Proofs.WordRAM.Session.PureAuxExprTransfer

/-! ## 0. List helpers -/

section ListHelpers

variable {α β α' β' : Type}

theorem foldr_map_hom (F : α → β → β) (F' : α' → β' → β') (φ : α → α') (ψ : β → β')
    (hF : ∀ y b, F' (φ y) (ψ b) = ψ (F y b)) :
    ∀ (ys : List α) (acc : β), (ys.map φ).foldr F' (ψ acc) = ψ (ys.foldr F acc)
  | [], _ => rfl
  | y :: ys, acc => by simp only [List.map_cons, List.foldr_cons, foldr_map_hom F F' φ ψ hF ys acc, hF]

theorem foldrX_map_hom (F : α → β → β) (F' : α' → β' → β') (G : α → β → ℕ)
    (G' : α' → β' → ℕ) (φ : α → α') (ψ : β → β')
    (hF : ∀ y b, F' (φ y) (ψ b) = ψ (F y b)) (hG : ∀ y b, G' (φ y) (ψ b) = G y b) :
    ∀ (ys : List α) (acc : β), foldrX F' G' (ys.map φ) (ψ acc) = foldrX F G ys acc
  | [], _ => rfl
  | y :: ys, acc => by
    simp only [List.map_cons, foldrX, foldr_map_hom F F' φ ψ hF ys acc, hG,
      foldrX_map_hom F F' G G' φ ψ hF hG ys acc]

end ListHelpers

/-! ## 1. Source-level obligation `srcFitsW` -/

/-- Source-level counterpart of `exprFitsW`: numeric side conditions on source evaluation,
replacing each `.op o a` node with `OpOK o (a.eval ρ)`. -/
@[expose] def srcFitsW {S₁ : Sig} {O₁ : Ops S₁} (w : ℕ)
    (OpOK : (o : O₁.Op) → (O₁.dom o).denote → Prop) :
    {Γ : List (Ty S₁)} → {t : Ty S₁} → Expr O₁ Γ t → Env Γ → Prop
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .none, _ | _, _, .nil, _ => True
  | _, _, .nat n, _ => Fits w n
  | _, _, .add a b, ρ => srcFitsW w OpOK a ρ ∧ srcFitsW w OpOK b ρ ∧ Fits w (a.eval ρ + b.eval ρ)
  | _, _, .mulK k a, ρ => Fits w k ∧ srcFitsW w OpOK a ρ ∧ Fits w (k * a.eval ρ)
  | _, _, .divK k a, ρ | _, _, .modK k a, ρ => Fits w k ∧ srcFitsW w OpOK a ρ
  | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ | _, _, .and a b, ρ
  | _, _, .pair a b, ρ | _, _, .take a b, ρ | _, _, .tget a b, ρ =>
      srcFitsW w OpOK a ρ ∧ srcFitsW w OpOK b ρ
  | _, _, .not a, ρ | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ
  | _, _, .some a, ρ | _, _, .len a, ρ | _, _, .tconst a, ρ => srcFitsW w OpOK a ρ
  | _, _, .ite c a b, ρ =>
      srcFitsW w OpOK c ρ ∧ (if c.eval ρ then srcFitsW w OpOK a ρ else srcFitsW w OpOK b ρ)
  | _, _, .caseOpt e n s, ρ => srcFitsW w OpOK e ρ ∧ match e.eval ρ with
      | Option.none => srcFitsW w OpOK n ρ | Option.some x => srcFitsW w OpOK s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => srcFitsW w OpOK e ρ ∧ match e.eval ρ with
      | Sum.inl x => srcFitsW w OpOK l (.cons x ρ) | Sum.inr y => srcFitsW w OpOK r (.cons y ρ)
  | _, _, .letE e b, ρ => srcFitsW w OpOK e ρ ∧ srcFitsW w OpOK b (.cons (e.eval ρ) ρ)
  | _, _, .op o a, ρ => srcFitsW w OpOK a ρ ∧ OpOK o (a.eval ρ)
  | _, _, .cons x l, ρ =>
      srcFitsW w OpOK x ρ ∧ srcFitsW w OpOK l ρ ∧ Fits w ((l.eval ρ).length + 1)
  | _, _, .appendL K a b, ρ => Fits w K ∧ srcFitsW w OpOK a ρ ∧ srcFitsW w OpOK b ρ
  | _, _, .findB K l p, ρ | _, _, .anyB K l p, ρ | _, _, .mapB K l p, ρ =>
      Fits w K ∧ srcFitsW w OpOK l ρ ∧ ∀ x ∈ (l.eval ρ).take K, srcFitsW w OpOK p (.cons x ρ)
  | _, _, .foldrB K l z f, ρ => Fits w K ∧ srcFitsW w OpOK l ρ ∧ srcFitsW w OpOK z ρ ∧
      ∀ (j : ℕ) (x : _), ((l.eval ρ).take K)[j]? = some x →
        srcFitsW w OpOK f (.cons x (.cons
          ((((l.eval ρ).take K).drop (j + 1)).foldr (fun y acc => f.eval (.cons y (.cons acc ρ)))
            (z.eval ρ)) ρ))
  | _, _, .tset m i a, ρ => srcFitsW w OpOK m ρ ∧ srcFitsW w OpOK i ρ ∧ srcFitsW w OpOK a ρ

/-! ## 2. Transfers T1 / T2 -/

section Transfer

variable {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
  {ι : Type} {T : OracleSpec ι} {I₁ : _root_.ReductionDsl.Iface S₁ T}
  {I₂ : _root_.ReductionDsl.Iface S₂ T} {auxT : Ty S₂}

/-- **T1.** `exprFitsW` of the compiled expression from source-level `srcFitsW` and `hOp`. -/
theorem exprFitsW_compilePureAuxExpr (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote) (aux : auxT.denote)
    (hOpE : ∀ o x,
      (M.opMacro o).eval (.cons (toVal M.fSort toDen (O₁.dom o) x) (.cons aux .nil)) =
        toVal M.fSort toDen (O₁.cod o) (O₁.eval o x))
    (w : ℕ) (enc : (b : S₂.Base) → S₂.den b → List Bool)
    (OpOK : (o : O₁.Op) → (O₁.dom o).denote → Prop)
    (hOp : ∀ o x, OpOK o x →
      exprFitsW w enc (M.opMacro o) (.cons (toVal M.fSort toDen (O₁.dom o) x) (.cons aux .nil)))
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) (ρ : Env Γ)
    (h : srcFitsW w OpOK e ρ) :
    exprFitsW w enc (compilePureAuxExpr M e) (mapEnvAux M.fSort toDen aux ρ) := by
  have hE := fun {Γ' t'} (e' : Expr O₁ Γ' t') (ρ' : Env Γ') =>
    compilePureAuxExpr_eval M toDen aux hOpE e' ρ'
  induction e with
  | var _ | unit | bool _ | none | nil => trivial
  | nat _ => exact h
  | add a b iha ihb => exact ⟨iha ρ h.1, ihb ρ h.2.1, by rw [hE a ρ, hE b ρ]; exact h.2.2⟩
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | take _ _ iha ihb | tget _ _ iha ihb => exact ⟨iha ρ h.1, ihb ρ h.2⟩
  | mulK _ a iha => exact ⟨h.1, iha ρ h.2.1, by rw [hE a ρ]; exact h.2.2⟩
  | divK _ _ iha | modK _ _ iha => exact ⟨h.1, iha ρ h.2⟩
  | not _ iha | fst _ iha | snd _ iha | inl _ iha | inr _ iha | some _ iha | len _ iha
  | tconst _ iha => exact iha ρ h
  | ite c _ _ ihc iha ihb =>
    refine ⟨ihc ρ h.1, ?_⟩
    have h2 := h.2
    show if (compilePureAuxExpr M c).eval (mapEnvAux M.fSort toDen aux ρ) then _ else _
    rw [hE c ρ]; dsimp only [toVal] at h2 ⊢
    cases hc : c.eval ρ <;> simp only [hc, ite_true, ite_false, Bool.false_eq_true] at h2 ⊢
    · exact ihb ρ h2
    · exact iha ρ h2
  | caseOpt e _ _ ihe ihn ihs =>
    refine ⟨ihe ρ h.1, ?_⟩; have h2 := h.2; rw [hE e ρ]
    rcases hx : e.eval ρ with _ | x <;> rw [hx] at h2
    · exact ihn ρ h2
    · exact ihs (.cons x ρ) h2
  | caseSum e _ _ ihe ihl ihr =>
    refine ⟨ihe ρ h.1, ?_⟩; have h2 := h.2; rw [hE e ρ]
    rcases hx : e.eval ρ with x | x <;> rw [hx] at h2
    · exact ihl (.cons x ρ) h2
    · exact ihr (.cons x ρ) h2
  | letE e _ ihe ihb =>
    refine ⟨ihe ρ h.1, ?_⟩
    show exprFitsW w enc _ (.cons ((compilePureAuxExpr M e).eval _) _)
    rw [hE e ρ]; exact ihb (.cons (e.eval ρ) ρ) h.2
  | op o a iha =>
    refine ⟨iha ρ h.1, ?_⟩
    show exprFitsW w enc (callPureMacroAux M.fSort auxT _ (M.opMacro o))
      (.cons ((compilePureAuxExpr M a).eval _) _)
    rw [hE a ρ]
    exact (exprFitsW_renameM w enc (M.opMacro o) _ _ _ fun _ v =>
      match v with
      | .zero => rfl
      | .succ .zero => get_auxVar M.fSort toDen aux ρ
      | .succ (.succ v') => nomatch v').2 (hOp o _ h.2)
  | cons _ l ihx ihl =>
    exact ⟨ihx ρ h.1, ihl ρ h.2.1, by rw [hE l ρ]; simpa only [toVal, List.length_map] using h.2.2⟩
  | appendL _ _ _ iha ihb => exact ⟨h.1, iha ρ h.2.1, ihb ρ h.2.2⟩
  | findB _ l _ ihl ihp | anyB _ l _ ihl ihp | mapB _ l _ ihl ihp =>
    refine ⟨h.1, ihl ρ h.2.1, fun x hx => ?_⟩
    rw [hE l ρ] at hx; simp only [toVal, ← List.map_take, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx; exact ihp (.cons y ρ) (h.2.2 y hy)
  | foldrB K l z f ihl ihz ihf =>
    refine ⟨h.1, ihl ρ h.2.1, ihz ρ h.2.2.1, fun j x hx => ?_⟩
    rw [hE l ρ] at hx ⊢; rw [hE z ρ]
    simp only [toVal, ← List.map_take, List.getElem?_map] at hx ⊢
    rcases hy : ((l.eval ρ).take K)[j]? with _ | y <;> rw [hy] at hx
    · cases hx
    · simp only [Option.map_some, Option.some.injEq] at hx; subst hx
      rw [← List.map_drop, foldr_map_hom _ _ _ _ fun y b => hE f (.cons y (.cons b ρ))]
      exact ihf _ (h.2.2.2 j y hy)
  | tset _ _ _ ihm ihi iha => exact ⟨ihm ρ h.1, ihi ρ h.2.1, iha ρ h.2.2⟩

/-- Per-op source weight induced by the macros: the target work of `M.opMacro o` at the mapped
operand. -/
@[expose] def macroWork (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote) (aux : auxT.denote)
    (opW : (o : O₂.Op) → (O₂.dom o).denote → ℕ) (o : O₁.Op) (x : (O₁.dom o).denote) : ℕ :=
  exprWork opW (M.opMacro o) (.cons (toVal M.fSort toDen (O₁.dom o) x) (.cons aux .nil))

/-- **T2.** The compiled per-op work equals the source work with weight `macroWork`. -/
theorem exprWork_compilePureAuxExpr (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (toDen : (b : S₁.Base) → S₁.den b → (M.fSort b).denote) (aux : auxT.denote)
    (hOpE : ∀ o x,
      (M.opMacro o).eval (.cons (toVal M.fSort toDen (O₁.dom o) x) (.cons aux .nil)) =
        toVal M.fSort toDen (O₁.cod o) (O₁.eval o x))
    (opW : (o : O₂.Op) → (O₂.dom o).denote → ℕ)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) (ρ : Env Γ) :
    exprWork opW (compilePureAuxExpr M e) (mapEnvAux M.fSort toDen aux ρ) =
      exprWork (macroWork M toDen aux opW) e ρ := by
  have hE := fun {Γ' t'} (e' : Expr O₁ Γ' t') (ρ' : Env Γ') =>
    compilePureAuxExpr_eval M toDen aux hOpE e' ρ'
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb | appendL _ _ _ iha ihb
  | cons _ _ iha ihb => simp only [compilePureAuxExpr, exprWork, iha ρ, ihb ρ]
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha | inl _ iha
  | inr _ iha | some _ iha | len _ iha | tconst _ iha => simp only [compilePureAuxExpr, exprWork, iha ρ]
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    simp only [compilePureAuxExpr, exprWork, ihc ρ, iha ρ, ihb ρ]
  | caseOpt e _ _ ihe ihn ihs =>
    simp only [compilePureAuxExpr, exprWork, ihe ρ, hE e ρ, toVal]
    rcases e.eval ρ with _ | x
    · simp only [Option.map_none, Option.elim_none, ihn ρ]
    · simp only [Option.map_some, Option.elim_some]; exact congrArg _ (ihs (.cons x ρ))
  | caseSum e _ _ ihe ihl ihr =>
    simp only [compilePureAuxExpr, exprWork, ihe ρ, hE e ρ, toVal]
    rcases e.eval ρ with x | x
    · simp only [Sum.map_inl, Sum.elim_inl]; exact congrArg _ (ihl (.cons x ρ))
    · simp only [Sum.map_inr, Sum.elim_inr]; exact congrArg _ (ihr (.cons x ρ))
  | letE e _ ihe ihb =>
    simp only [compilePureAuxExpr, exprWork, ihe ρ, hE e ρ]; exact congrArg _ (ihb (.cons (e.eval ρ) ρ))
  | op o a iha =>
    simp only [compilePureAuxExpr, exprWork, iha ρ, hE a ρ]
    exact congrArg _ (exprWork_renameM opW (M.opMacro o) _ _ _ fun _ v =>
      match v with
      | .zero => rfl
      | .succ .zero => get_auxVar M.fSort toDen aux ρ
      | .succ (.succ v') => nomatch v')
  | findB _ l _ ihl ihp | anyB _ l _ ihl ihp | mapB _ l _ ihl ihp =>
    simp only [compilePureAuxExpr, exprWork, ihl ρ, hE l ρ, toVal, loopX, ← List.map_take,
      List.map_map]
    exact congrArg _ (congrArg List.sum (List.map_congr_left fun y _ => ihp (.cons y ρ)))
  | foldrB _ l z f ihl ihz ihf =>
    simp only [compilePureAuxExpr, exprWork, ihl ρ, ihz ρ, hE l ρ, hE z ρ, toVal, ← List.map_take]
    exact congrArg _ (foldrX_map_hom _ _ _ _ _ _ (fun y b => hE f (.cons y (.cons b ρ)))
      (fun y b => ihf (.cons y (.cons b ρ))) _ _)

end Transfer

end Computational.Proofs.WordRAM.Session.PureAuxExprTransfer
