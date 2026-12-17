/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.ReductionDsl.Core

/-!
# Dynamic per-op work along an expression evaluation

Defines `exprWork opX e ρ` summing a per-call weight `opX o x` over the operator calls performed by
`e` at `ρ`, along with its static cost bound (`exprWork_le_cost_on`), subadditivity
(`exprWork_le_add`), and homogeneity (`exprWork_mul`).
-/
open ReductionDsl (Env Expr Ops Sig Ty)

public section

namespace Computational.Proofs.ReductionDsl.CostAlg.Work

set_option autoImplicit false

open _root_.ReductionDsl (Sig Ty Env Ops Expr)

variable {S : Sig} {O : Ops S}

/-- Work of a bounded loop: the body's work summed over the (at most `K`) iterations. -/
@[expose] def loopX {α : Type} (K : ℕ) (xs : List α) (f : α → ℕ) : ℕ := ((xs.take K).map f).sum

/-- Work of `foldr f z xs` when the step on `x` with accumulator `acc` costs `g x acc`. -/
@[expose] def foldrX {α β : Type} (f : α → β → β) (g : α → β → ℕ) : List α → β → ℕ
  | [], _ => 0
  | x :: xs, z => g x (xs.foldr f z) + foldrX f g xs z

/-- Every `.op o _` in `e` satisfies `P o`. -/
@[expose] def ExprOps (P : O.Op → Prop) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => True
  | _, _, .op o a => P o ∧ ExprOps P a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => ExprOps P a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => ExprOps P a ∧ ExprOps P b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => ExprOps P a ∧ ExprOps P b ∧ ExprOps P c

/-- Dynamic per-op work of evaluating `e` at `ρ`, with per-call weight `opX`. -/
@[expose] def exprWork (opX : (o : O.Op) → (O.dom o).denote → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Env Γ → ℕ
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => 0
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ
  | _, _, .some a, ρ | _, _, .len a, ρ | _, _, .tconst a, ρ => exprWork opX a ρ
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ => exprWork opX a ρ + exprWork opX b ρ
  | _, _, .ite c a b, ρ => exprWork opX c ρ + max (exprWork opX a ρ) (exprWork opX b ρ)
  | _, _, .caseOpt e n s, ρ =>
    exprWork opX e ρ + Option.elim (e.eval ρ) (exprWork opX n ρ) (fun v => exprWork opX s (.cons v ρ))
  | _, _, .caseSum e l r, ρ => exprWork opX e ρ +
    Sum.elim (fun a => exprWork opX l (.cons a ρ)) (fun b => exprWork opX r (.cons b ρ)) (e.eval ρ)
  | _, _, .letE x b, ρ => exprWork opX x ρ + exprWork opX b (.cons (x.eval ρ) ρ)
  | _, _, .op o a, ρ => exprWork opX a ρ + opX o (a.eval ρ)
  | _, _, .findB K l q, ρ | _, _, .anyB K l q, ρ | _, _, .mapB K l q, ρ =>
    exprWork opX l ρ + loopX K (l.eval ρ) (fun x => exprWork opX q (.cons x ρ))
  | _, _, .foldrB K l z f, ρ => exprWork opX l ρ + exprWork opX z ρ +
    foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (fun x acc => exprWork opX f (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ)
  | _, _, .tset m i a, ρ => exprWork opX m ρ + exprWork opX i ρ + exprWork opX a ρ

theorem loopX_le_mul {α : Type} (K c : ℕ) (xs : List α) {f : α → ℕ} (hf : ∀ x, f x ≤ c) :
    loopX K xs f ≤ K * c := by
  unfold loopX
  calc ((xs.take K).map f).sum
      ≤ ((xs.take K).map (fun _ => c)).sum := List.sum_le_sum (fun x _ => hf x)
    _ = (xs.take K).length * c := by simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    _ ≤ K * c := Nat.mul_le_mul_right c (List.length_take_le K xs)

theorem foldrX_le_length_mul {α β : Type} (f : α → β → β) {g : α → β → ℕ} (c : ℕ)
    (hg : ∀ x acc, g x acc ≤ c) : ∀ (xs : List α) (z : β), foldrX f g xs z ≤ xs.length * c
  | [], _ => Nat.zero_le _
  | x :: xs, z => by
    have := foldrX_le_length_mul f c hg xs z; have := hg x (xs.foldr f z)
    simp only [foldrX, List.length_cons, Nat.succ_mul]; omega

theorem foldrX_le_mul {α β : Type} (f : α → β → β) {g : α → β → ℕ} (K c : ℕ) (xs : List α)
    (z : β) (hg : ∀ x acc, g x acc ≤ c) : foldrX f g (xs.take K) z ≤ K * c :=
  (foldrX_le_length_mul f c hg (xs.take K) z).trans
    (Nat.mul_le_mul_right c (List.length_take_le K xs))

theorem loopX_le_add {α : Type} (K : ℕ) (xs : List α) (f g h : α → ℕ) (hf : ∀ x, f x ≤ g x + h x) :
    loopX K xs f ≤ loopX K xs g + loopX K xs h := by
  unfold loopX; rw [← List.sum_map_add]; exact List.sum_le_sum (fun x _ => hf x)

theorem foldrX_le_add {α β : Type} (f : α → β → β) (g g₁ g₂ : α → β → ℕ)
    (hg : ∀ x acc, g x acc ≤ g₁ x acc + g₂ x acc) :
    ∀ (xs : List α) (z : β), foldrX f g xs z ≤ foldrX f g₁ xs z + foldrX f g₂ xs z
  | [], _ => Nat.zero_le _
  | x :: xs, z => by
    have := foldrX_le_add f g g₁ g₂ hg xs z; have := hg x (xs.foldr f z)
    simp only [foldrX]; omega

theorem loopX_mul {α : Type} (K κ : ℕ) (xs : List α) (f : α → ℕ) :
    loopX K xs (fun x => κ * f x) = κ * loopX K xs f := by
  unfold loopX; rw [List.sum_map_mul_left]

theorem foldrX_mul {α β : Type} (f : α → β → β) (g : α → β → ℕ) (κ : ℕ) :
    ∀ (xs : List α) (z : β), foldrX f (fun x acc => κ * g x acc) xs z = κ * foldrX f g xs z
  | [], _ => by simp only [foldrX, Nat.mul_zero]
  | x :: xs, z => by simp only [foldrX, foldrX_mul f g κ xs z, Nat.mul_add]

/-- Static bound: per-call work at most `cOp * O.cost o` gives total work at most `cOp * e.cost`. -/
theorem exprWork_le_cost_on {opX : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop} {cOp : ℕ}
    (hop : ∀ (o : O.Op), P o → ∀ (x : (O.dom o).denote), opX o x ≤ cOp * O.cost o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps P e → ∀ (ρ : Env Γ),
      exprWork opX e ρ ≤ cOp * e.cost := by
  intro Γ t e
  induction e with
  | var | unit | bool | nat | none | nil => intros; exact Nat.zero_le _
  | op o a iha =>
    intro he ρ; have := iha he.2 ρ; have := hop o he.1 (a.eval ρ)
    simp only [exprWork, ReductionDsl.Expr.cost, Nat.mul_add]; omega
  | letE a b iha ihb =>
    intro he ρ; have := iha he.1 ρ; have := ihb he.2 (.cons (a.eval ρ) ρ)
    simp only [exprWork, ReductionDsl.Expr.cost, Nat.mul_add, Nat.mul_one]; omega
  | ite c a b ihc iha ihb =>
    intro he ρ; have := ihc he.1 ρ; have := iha he.2.1 ρ; have := ihb he.2.2 ρ
    have := max_le (le_trans (iha he.2.1 ρ) (Nat.mul_le_mul_left cOp (Nat.le_max_left _ _)))
      (le_trans (ihb he.2.2 ρ) (Nat.mul_le_mul_left cOp (Nat.le_max_right _ _)))
    simp only [exprWork, ReductionDsl.Expr.cost, Nat.mul_add, Nat.mul_one]; omega
  | caseOpt e n s ihe ihn ihs =>
    intro he ρ; have := ihe he.1 ρ
    simp only [exprWork, ReductionDsl.Expr.cost, Nat.mul_add, Nat.mul_one]
    cases e.eval ρ with
    | none =>
      have := le_trans (ihn he.2.1 ρ) (Nat.mul_le_mul_left cOp (Nat.le_max_left n.cost s.cost))
      simp only [Option.elim]; omega
    | some v =>
      have := le_trans (ihs he.2.2 (.cons v ρ)) (Nat.mul_le_mul_left cOp (Nat.le_max_right n.cost s.cost))
      simp only [Option.elim]; omega
  | caseSum e l r ihe ihl ihr =>
    intro he ρ; have := ihe he.1 ρ
    simp only [exprWork, ReductionDsl.Expr.cost, Nat.mul_add, Nat.mul_one]
    cases e.eval ρ with
    | inl v =>
      have := le_trans (ihl he.2.1 (.cons v ρ)) (Nat.mul_le_mul_left cOp (Nat.le_max_left l.cost r.cost))
      simp only [Sum.elim_inl]; omega
    | inr v =>
      have := le_trans (ihr he.2.2 (.cons v ρ)) (Nat.mul_le_mul_left cOp (Nat.le_max_right l.cost r.cost))
      simp only [Sum.elim_inr]; omega
  | findB K l q ihl ihq | anyB K l q ihl ihq | mapB K l q ihl ihq =>
    intro he ρ; have := ihl he.1 ρ
    have hloop := loopX_le_mul K (cOp * q.cost) (l.eval ρ) (fun x => ihq he.2 (.cons x ρ))
    rw [Nat.mul_left_comm] at hloop
    simp only [exprWork, ReductionDsl.Expr.cost, Nat.mul_add, Nat.mul_one]; omega
  | foldrB K l z f ihl ihz ihf =>
    intro he ρ; have := ihl he.1 ρ; have := ihz he.2.1 ρ
    have hfx := foldrX_le_mul (fun x acc => f.eval (.cons x (.cons acc ρ))) K (cOp * f.cost)
      (l.eval ρ) (z.eval ρ) (fun x acc => ihf he.2.2 (.cons x (.cons acc ρ)))
    rw [Nat.mul_left_comm] at hfx
    simp only [exprWork, ReductionDsl.Expr.cost, Nat.mul_add, Nat.mul_one]; omega
  | _ =>
    intro he ρ; simp only [exprWork, ReductionDsl.Expr.cost, Nat.mul_add, Nat.mul_one]
    first
    | (have := ‹_ → ∀ _, _› he ρ; omega)
    | (have := ‹_ → ∀ _, _› he.1 ρ; have := ‹_ → ∀ _, _› he.2 ρ; omega)
    | (rename_i iha ihb ihc; have := iha he.1 ρ; have := ihb he.2.1 ρ; have := ihc he.2.2 ρ; omega)

/-- Subadditivity of `exprWork` in the per-op extra time (on ops satisfying `P`). -/
theorem exprWork_le_add {f f₁ f₂ : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop}
    (hop : ∀ (o : O.Op), P o → ∀ (x : (O.dom o).denote), f o x ≤ f₁ o x + f₂ o x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps P e → ∀ (ρ : Env Γ),
      exprWork f e ρ ≤ exprWork f₁ e ρ + exprWork f₂ e ρ := by
  intro Γ t e
  induction e with
  | var | unit | bool | nat | none | nil => intros; exact Nat.zero_le _
  | op o a iha =>
    intro he ρ; have := iha he.2 ρ; have := hop o he.1 (a.eval ρ); simp only [exprWork]; omega
  | letE a b iha ihb =>
    intro he ρ; have := iha he.1 ρ; have := ihb he.2 (.cons (a.eval ρ) ρ); simp only [exprWork]; omega
  | caseOpt e n s ihe ihn ihs =>
    intro he ρ; have := ihe he.1 ρ; simp only [exprWork]
    cases e.eval ρ with
    | none => have := ihn he.2.1 ρ; simp only [Option.elim]; omega
    | some v => have := ihs he.2.2 (.cons v ρ); simp only [Option.elim]; omega
  | caseSum e l r ihe ihl ihr =>
    intro he ρ; have := ihe he.1 ρ; simp only [exprWork]
    cases e.eval ρ with
    | inl v => have := ihl he.2.1 (.cons v ρ); simp only [Sum.elim_inl]; omega
    | inr v => have := ihr he.2.2 (.cons v ρ); simp only [Sum.elim_inr]; omega
  | findB K l q ihl ihq | anyB K l q ihl ihq | mapB K l q ihl ihq =>
    intro he ρ; have := ihl he.1 ρ
    have := loopX_le_add K (l.eval ρ) _ _ _ (fun x => ihq he.2 (.cons x ρ))
    simp only [exprWork]; omega
  | foldrB K l z fb ihl ihz ihf =>
    intro he ρ; have := ihl he.1 ρ; have := ihz he.2.1 ρ
    have := foldrX_le_add (fun x acc => fb.eval (.cons x (.cons acc ρ))) _ _ _
      (fun x acc => ihf he.2.2 (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ)
    simp only [exprWork]; omega
  | _ =>
    intro he ρ; simp only [exprWork]
    first
    | (have := ‹_ → ∀ _, _› he ρ; omega)
    | (have := ‹_ → ∀ _, _› he.1 ρ; have := ‹_ → ∀ _, _› he.2 ρ; omega)
    | (rename_i iha ihb ihc; have := iha he.1 ρ; have := ihb he.2.1 ρ; have := ihc he.2.2 ρ; omega)

/-- `exprWork` is homogeneous in the per-op extra time. -/
theorem exprWork_mul (f : (o : O.Op) → (O.dom o).denote → ℕ) (κ : ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ),
      exprWork (fun o x => κ * f o x) e ρ = κ * exprWork f e ρ := by
  intro Γ t e
  induction e with
  | caseOpt e n s ihe ihn ihs =>
    intro ρ; simp only [exprWork, ihe ρ, Nat.mul_add]
    cases e.eval ρ with
    | none => simp only [Option.elim, ihn ρ]
    | some v => simp only [Option.elim, ihs]
  | caseSum e l r ihe ihl ihr =>
    intro ρ; simp only [exprWork, ihe ρ, Nat.mul_add]
    cases e.eval ρ with
    | inl v => simp only [Sum.elim_inl, ihl]
    | inr v => simp only [Sum.elim_inr, ihr]
  | _ =>
    intro ρ
    simp only [exprWork, loopX_mul, foldrX_mul, Nat.mul_add, Nat.mul_zero, Nat.mul_max_mul_left, *]

end Computational.Proofs.ReductionDsl.CostAlg.Work
