/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.CostAlg.OpTableHonest  -- proof-setup: allow-public-import

/-!
# G3: per-op honest work against the static I/O charge `Expr.ioCharge W`

Connects dynamic per-call I/O work (`exprIO`) to static `Expr.ioCharge W` via `ExprCalls`
and proves the additive honest bound `exprWork_le_honest_static`.
-/
open ReductionDsl (Env Expr Ops Sig Ty)

public section

namespace Computational.Proofs.ReductionDsl.CostAlg.IoWork

open Computational.Proofs.ReductionDsl.CostAlg.OpTableHonest (exprIO exprWork_le_honest
  OpTableOKHonestOn)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork exprWork_le_cost_on foldrX
  foldrX_le_mul loopX loopX_le_mul)

set_option autoImplicit false

open _root_.ReductionDsl (Sig Ty Env Ops Expr)

variable {S : Sig} {O : Ops S}

/-- Every accumulator step of `foldr f z xs` satisfies `Q` (mirrors `foldrX`). -/
@[expose] def foldrAll {α β : Type} (f : α → β → β) (Q : α → β → Prop) : List α → β → Prop
  | [], _ => True
  | x :: xs, z => Q x (xs.foldr f z) ∧ foldrAll f Q xs z

/-- Every operator call charged by `exprWork _ e ρ` satisfies `Q`. -/
@[expose] def ExprCalls (Q : (o : O.Op) → (O.dom o).denote → Prop) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Env Γ → Prop
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _
  | _, _, .nil, _ => True
  | _, _, .op o a, ρ => ExprCalls Q a ρ ∧ Q o (a.eval ρ)
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ | _, _, .some a, ρ
  | _, _, .len a, ρ | _, _, .tconst a, ρ => ExprCalls Q a ρ
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ => ExprCalls Q a ρ ∧ ExprCalls Q b ρ
  | _, _, .letE a b, ρ => ExprCalls Q a ρ ∧ ExprCalls Q b (.cons (a.eval ρ) ρ)
  | _, _, .ite c a b, ρ | _, _, .tset c a b, ρ =>
    ExprCalls Q c ρ ∧ ExprCalls Q a ρ ∧ ExprCalls Q b ρ
  | _, _, .caseOpt e n s, ρ =>
    ExprCalls Q e ρ ∧ Option.elim (e.eval ρ) (ExprCalls Q n ρ) (fun v => ExprCalls Q s (.cons v ρ))
  | _, _, .caseSum e l r, ρ => ExprCalls Q e ρ ∧
    Sum.elim (fun a => ExprCalls Q l (.cons a ρ)) (fun b => ExprCalls Q r (.cons b ρ)) (e.eval ρ)
  | _, _, .findB K l q, ρ | _, _, .anyB K l q, ρ | _, _, .mapB K l q, ρ =>
    ExprCalls Q l ρ ∧ ∀ x ∈ (l.eval ρ).take K, ExprCalls Q q (.cons x ρ)
  | _, _, .foldrB K l z f, ρ => ExprCalls Q l ρ ∧ ExprCalls Q z ρ ∧
    foldrAll (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (fun x acc => ExprCalls Q f (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ)

theorem loopX_mono {α : Type} (K : ℕ) (xs : List α) {f g : α → ℕ}
    (h : ∀ x ∈ xs.take K, f x ≤ g x) : loopX K xs f ≤ loopX K xs g :=
  List.sum_le_sum h

theorem foldrX_mono {α β : Type} (f : α → β → β) {g h : α → β → ℕ} :
    ∀ (xs : List α) (z : β), foldrAll f (fun x acc => g x acc ≤ h x acc) xs z →
      foldrX f g xs z ≤ foldrX f h xs z
  | [], _, _ => le_rfl
  | _ :: xs, z, hc => by have := foldrX_mono f xs z hc.2; have := hc.1; simp only [foldrX]; omega

theorem foldrAll_imp {α β : Type} (f : α → β → β) {Q R : α → β → Prop}
    (hQR : ∀ x acc, Q x acc → R x acc) :
    ∀ (xs : List α) (z : β), foldrAll f Q xs z → foldrAll f R xs z
  | [], _, _ => trivial
  | _ :: xs, z, hc => ⟨hQR _ _ hc.1, foldrAll_imp f hQR xs z hc.2⟩

/-- Monotonicity of `exprWork` in the per-call weight, on the calls actually charged. -/
theorem exprWork_mono_calls {f g : (o : O.Op) → (O.dom o).denote → ℕ} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ),
      ExprCalls (fun o x => f o x ≤ g o x) e ρ → exprWork f e ρ ≤ exprWork g e ρ := by
  intro Γ t e
  induction e with
  | var | unit | bool | nat | none | nil => intros; exact le_rfl
  | op _ _ iha => intro ρ hc; have := iha ρ hc.1; have := hc.2; simp only [exprWork]; omega
  | letE _ _ iha ihb => intro ρ hc; have := iha ρ hc.1; have := ihb _ hc.2; simp only [exprWork]; omega
  | caseOpt e n s ihe ihn ihs =>
    intro ρ hc; have := ihe ρ hc.1; have h2 := hc.2; simp only [exprWork]; revert h2
    cases e.eval ρ with
    | none => intro h2; have := ihn ρ h2; simp only [Option.elim]; omega
    | some v => intro h2; have := ihs _ h2; simp only [Option.elim]; omega
  | caseSum e l r ihe ihl ihr =>
    intro ρ hc; have := ihe ρ hc.1; have h2 := hc.2; simp only [exprWork]; revert h2
    cases e.eval ρ with
    | inl v => intro h2; have := ihl _ h2; simp only [Sum.elim_inl]; omega
    | inr v => intro h2; have := ihr _ h2; simp only [Sum.elim_inr]; omega
  | findB K l _ ihl ihq | anyB K l _ ihl ihq | mapB K l _ ihl ihq =>
    intro ρ hc; have := ihl ρ hc.1
    have := loopX_mono K (l.eval ρ) (fun x hx => ihq _ (hc.2 x hx))
    simp only [exprWork]; omega
  | foldrB K l z fb ihl ihz ihf =>
    intro ρ hc; have := ihl ρ hc.1; have := ihz ρ hc.2.1
    have := foldrX_mono (fun x acc => fb.eval (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ)
      (foldrAll_imp _ (fun _ _ h => ihf _ h) _ _ hc.2.2)
    simp only [exprWork]; omega
  | _ =>
    intro ρ hc; simp only [exprWork]
    first
    | (have := ‹∀ _, _ → _› ρ hc; omega)
    | (have := ‹∀ _, _ → _› ρ hc.1; have := ‹∀ _, _ → _› ρ hc.2; omega)
    | (rename_i iha ihb ihc; have := iha ρ hc.1; have := ihb ρ hc.2.1; have := ihc ρ hc.2.2; omega)

/-- Static per-op I/O cap at width `W`: the input and output caps of `o`. -/
@[expose] def capW (W : ℕ) (o : O.Op) : ℕ := (O.dom o).ioCap W + (O.cod o).ioCap W

/-- The call `O.eval o x` moves at most its static cap of I/O words. -/
@[expose] def IoCapped (W : ℕ) (o : O.Op) (x : (O.dom o).denote) : Prop := O.ioW o x ≤ capW W o

/-- The static per-op cap summed over the charged calls is at most `Expr.ioCharge W`. -/
theorem exprWork_capW_le_ioCharge (W : ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ),
      exprWork (fun o _ => capW W o) e ρ ≤ e.ioCharge W := by
  intro Γ t e
  induction e with
  | var | unit | bool | nat | none | nil => intros; exact Nat.zero_le _
  | op o _ iha =>
    intro ρ; have := iha ρ
    have : capW (O := O) W o = (O.dom o).ioCap W + (O.cod o).ioCap W := rfl
    simp only [exprWork, ReductionDsl.Expr.ioCharge]; omega
  | letE a _ iha ihb =>
    intro ρ; have := iha ρ; have := ihb (.cons (a.eval ρ) ρ)
    simp only [exprWork, ReductionDsl.Expr.ioCharge]; omega
  | caseOpt e n s ihe ihn ihs =>
    intro ρ; have := ihe ρ; simp only [exprWork, ReductionDsl.Expr.ioCharge]
    cases e.eval ρ with
    | none => have := ihn ρ; simp only [Option.elim]; omega
    | some v => have := ihs (.cons v ρ); simp only [Option.elim]; omega
  | caseSum e l r ihe ihl ihr =>
    intro ρ; have := ihe ρ; simp only [exprWork, ReductionDsl.Expr.ioCharge]
    cases e.eval ρ with
    | inl v => have := ihl (.cons v ρ); simp only [Sum.elim_inl]; omega
    | inr v => have := ihr (.cons v ρ); simp only [Sum.elim_inr]; omega
  | findB K l q ihl ihq | anyB K l q ihl ihq | mapB K l q ihl ihq =>
    intro ρ; have := ihl ρ
    have := loopX_le_mul K (q.ioCharge W) (l.eval ρ) (fun x => ihq (.cons x ρ))
    simp only [exprWork, ReductionDsl.Expr.ioCharge]; omega
  | foldrB K l z f ihl ihz ihf =>
    intro ρ; have := ihl ρ; have := ihz ρ
    have := foldrX_le_mul (fun x acc => f.eval (.cons x (.cons acc ρ))) K (f.ioCharge W)
      (l.eval ρ) (z.eval ρ) (fun x acc => ihf (.cons x (.cons acc ρ)))
    simp only [exprWork, ReductionDsl.Expr.ioCharge]; omega
  | _ =>
    intro ρ; simp only [exprWork, ReductionDsl.Expr.ioCharge]
    first
    | (have := ‹∀ _, _› ρ; omega)
    | (rename_i iha ihb; have := iha ρ; have := ihb ρ; omega)
    | (rename_i iha ihb ihc; have := iha ρ; have := ihb ρ; have := ihc ρ; omega)

/-- Dynamic I/O is bounded by the static charge when every charged call is `IoCapped W`. -/
theorem exprIO_le_ioCharge (W : ℕ) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ)
    (hc : ExprCalls (IoCapped W) e ρ) : exprIO e ρ ≤ e.ioCharge W :=
  (exprWork_mono_calls (g := fun o _ => capW W o) e ρ hc).trans (exprWork_capW_le_ioCharge W e ρ)

/-- Additive honest bound: `exprWork opX e ρ ≤ κop * e.cost + κop * e.ioCharge W`. -/
theorem exprWork_le_honest_static {opX : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop}
    {κop : ℕ} (h : OpTableOKHonestOn opX P κop) (W : ℕ) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (he : ExprOps P e) (ρ : Env Γ) (hc : ExprCalls (IoCapped W) e ρ) :
    exprWork opX e ρ ≤ κop * e.cost + κop * e.ioCharge W := by
  have := exprWork_le_honest h e he ρ
  have := Nat.mul_le_mul_left κop (exprIO_le_ioCharge W e ρ hc)
  omega

/-- Static cost bound from a per-call bound holding only on the charged calls. -/
theorem exprWork_le_cost_of_calls {opX : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop}
    {cOp : ℕ} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : ExprOps P e) (ρ : Env Γ)
    (hc : ExprCalls (fun o x => opX o x ≤ cOp * O.cost o) e ρ) :
    exprWork opX e ρ ≤ cOp * e.cost :=
  (exprWork_mono_calls (g := fun o _ => cOp * O.cost o) e ρ hc).trans
    (exprWork_le_cost_on (P := P) (fun _ _ _ => le_rfl) e he ρ)

theorem ExprCalls.imp {Q R : (o : O.Op) → (O.dom o).denote → Prop}
    (hQR : ∀ o x, Q o x → R o x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), ExprCalls Q e ρ → ExprCalls R e ρ := by
  intro Γ t e
  induction e with
  | var | unit | bool | nat | none | nil => intros; trivial
  | op _ _ iha => intro ρ hc; exact ⟨iha ρ hc.1, hQR _ _ hc.2⟩
  | letE _ _ iha ihb => intro ρ hc; exact ⟨iha ρ hc.1, ihb _ hc.2⟩
  | caseOpt e _ _ ihe ihn ihs =>
    intro ρ hc; refine ⟨ihe ρ hc.1, ?_⟩; have h2 := hc.2; revert h2
    cases e.eval ρ with
    | none => intro h2; exact ihn ρ h2
    | some v => intro h2; exact ihs _ h2
  | caseSum e _ _ ihe ihl ihr =>
    intro ρ hc; refine ⟨ihe ρ hc.1, ?_⟩; have h2 := hc.2; revert h2
    cases e.eval ρ with
    | inl v => intro h2; exact ihl _ h2
    | inr v => intro h2; exact ihr _ h2
  | findB _ _ _ ihl ihq | anyB _ _ _ ihl ihq | mapB _ _ _ ihl ihq =>
    intro ρ hc; exact ⟨ihl ρ hc.1, fun x hx => ihq _ (hc.2 x hx)⟩
  | foldrB _ _ _ _ ihl ihz ihf =>
    intro ρ hc; exact ⟨ihl ρ hc.1, ihz ρ hc.2.1, foldrAll_imp _ (fun _ _ h => ihf _ h) _ _ hc.2.2⟩
  | _ =>
    intro ρ hc
    first
    | exact ‹∀ _, _ → _› ρ hc
    | exact ⟨‹∀ _, _ → _› ρ hc.1, ‹∀ _, _ → _› ρ hc.2⟩
    | (rename_i iha ihb ihc; exact ⟨iha ρ hc.1, ihb ρ hc.2.1, ihc ρ hc.2.2⟩)

end Computational.Proofs.ReductionDsl.CostAlg.IoWork
