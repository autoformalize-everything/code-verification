/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.IoChargeF -- proof-setup: allow-public-import

/-!
# Run-Local Fixed-Width Preservation (`RunFixFits`)

Fixed-width counterpart of the run-local size lemmas of `GRedBoundedOfBounds`: under a fixity `F`
with `F.natBits = none`, every run value of a reduction is `Ty.FixFits F` whenever its input,
encoded game queries (`AllGameQueriesFixFits`), and target answers (`Iface.AnswerOk`) are,
provided every operator node satisfies `OpsFixHonestOnE` and samplers satisfy `SampFixHonest`.
-/
open ReductionDsl (AllGameQueriesFixFits Comp CostedReduction Env Expr GameCodec Iface Mid Ops
  Samplers Sig TwoStageCostedReduction Ty Var consumeFirstML_mem findML_mem foldML_fits_when
  handlerImpl iterM_fits_when mapML_mem_when mem_supportWhen_bind_iff mem_supportWhen_map_iff
  mem_supportWhen_pure_iff mem_supportWhen_query_iff runFuel supportWhen supportWhen_subset_support)

public section

namespace Computational.Proofs.ReductionDsl.RunFixFits

set_option autoImplicit false

open OracleComp OracleSpec

section Defs

variable {S : Sig}

/-- Every entry of an environment satisfies `Ty.FixFits F`. -/
@[expose] def _root_.ReductionDsl.Env.FixFits (F : ReductionDsl.Ty.Fix S) :
    {Γ : List (Ty S)} → Env Γ → Prop
  | _, .nil => True
  | _, .cons (t := t) x ρ => t.FixFits F x ∧ ReductionDsl.Env.FixFits F ρ

/-- Samplers map `Ty.FixFits F` inputs to `Ty.FixFits F` outputs. -/
@[expose] def SampFixHonest (X : Samplers S) (F : ReductionDsl.Ty.Fix S) : Prop :=
  ∀ s x, (X.sDom s).FixFits F x → ∀ y ∈ support (X.samp s x), (X.sTy s).FixFits F y

private theorem fixFits_get {F : ReductionDsl.Ty.Fix S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (ρ : Env Γ) (v : Var Γ t),
      ReductionDsl.Env.FixFits F ρ → t.FixFits F (ρ.get v)
  | _, _, .cons _ _, .zero, hρ => hρ.1
  | _, _, .cons _ ρ, .succ v, hρ => fixFits_get ρ v hρ.2

private theorem ffNil {F : ReductionDsl.Ty.Fix S} :
    ReductionDsl.Env.FixFits F (Env.nil : Env ([] : List (Ty S))) := trivial

private theorem ffCons {F : ReductionDsl.Ty.Fix S} {Γ : List (Ty S)} {t : Ty S} {x : t.denote}
    {ρ : Env Γ} (hx : t.FixFits F x) (hρ : ReductionDsl.Env.FixFits F ρ) :
    ReductionDsl.Env.FixFits F (.cons x ρ) := ⟨hx, hρ⟩

private theorem fixFits_nat {F : ReductionDsl.Ty.Fix S} (hN : F.natBits = Option.none) (n : ℕ) :
    ReductionDsl.Ty.FixFits F (.nat : Ty S) n := fun _ hk => by rw [hN] at hk; cases hk

end Defs

section ArgOps

variable {S : Sig} {O : Ops S}

/-- Boolean predicate on operator nodes inspecting both operator tag and argument expression. -/
abbrev OpArgPred (O : Ops S) : Type := ∀ {Γ : List (Ty S)} (o : O.Op), Expr O Γ (O.dom o) → Bool

@[expose] def _root_.ReductionDsl.Expr.allOpsE (pe : OpArgPred O) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => a.allOpsE pe
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b
  | _, _, .tget a b => a.allOpsE pe && b.allOpsE pe
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => a.allOpsE pe && (b.allOpsE pe && c.allOpsE pe)
  | _, _, .op o a => pe o a && a.allOpsE pe

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Every operator node of `c` (including those inside its expressions) satisfies `pe`. -/
@[expose] def _root_.ReductionDsl.Comp.allOpsE (pe : OpArgPred O) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => e.allOpsE pe
  | _, _, .bind c k => c.allOpsE pe && k.allOpsE pe
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .consumeFirstM _ a b c | _, _, .foldM _ a b c =>
    a.allOpsE pe && (b.allOpsE pe && c.allOpsE pe)
  | _, _, .iter _ a b | _, _, .findM _ a b | _, _, .anyM _ a b | _, _, .mapM _ a b =>
    a.allOpsE pe && b.allOpsE pe

variable {κ : Type} {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out ch rIn2 : Ty S}

/-- Every operator node of a one-stage reduction satisfies `pe`. -/
@[expose] def _root_.ReductionDsl.CostedReduction.allOpsE (R : CostedReduction O I G C rIn aIn aOut out)
    (pe : OpArgPred O) : Bool :=
  R.init.allOpsE pe && (R.handle.allOpsE pe && R.finish.allOpsE pe)

/-- Every operator node of a two-stage reduction satisfies `pe`. -/
@[expose] def _root_.ReductionDsl.TwoStageCostedReduction.allOpsE
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (pe : OpArgPred O) : Bool :=
  R.init.allOpsE pe && (R.handlePre.allOpsE pe && (R.handlePost.allOpsE pe &&
    (R.chDone.allOpsE pe && (R.resume.allOpsE pe && R.finish.allOpsE pe))))

theorem _root_.ReductionDsl.Expr.allOps_of_allOpsE {pe : OpArgPred O} {p : O.Op → Bool}
    (hpq : ∀ {Γ : List (Ty S)} (o : O.Op) (a : Expr O Γ (O.dom o)), pe o a = true → p o = true)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : e.allOpsE pe = true → e.allOps p = true := by
  induction e with
  | op o a ih =>
    simp only [ReductionDsl.Expr.allOpsE, _root_.ReductionDsl.Expr.allOps, Bool.and_eq_true]
    exact fun h => ⟨hpq o a h.1, ih h.2⟩
  | _ => simp_all [ReductionDsl.Expr.allOpsE, _root_.ReductionDsl.Expr.allOps]

theorem _root_.ReductionDsl.Comp.allOps_of_allOpsE {pe : OpArgPred O} {p : O.Op → Bool}
    (hpq : ∀ {Γ : List (Ty S)} (o : O.Op) (a : Expr O Γ (O.dom o)), pe o a = true → p o = true)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) : c.allOpsE pe = true → c.allOps p = true := by
  induction c <;>
    simp_all [ReductionDsl.Comp.allOpsE, _root_.ReductionDsl.Comp.allOps, ReductionDsl.Expr.allOps_of_allOpsE hpq]

theorem _root_.ReductionDsl.CostedReduction.allOps_of_allOpsE {pe : OpArgPred O} {p : O.Op → Bool}
    (hpq : ∀ {Γ : List (Ty S)} (o : O.Op) (a : Expr O Γ (O.dom o)), pe o a = true → p o = true)
    (R : CostedReduction O I G C rIn aIn aOut out) : R.allOpsE pe = true → R.allOps p = true := by
  simp only [ReductionDsl.CostedReduction.allOpsE, _root_.ReductionDsl.CostedReduction.allOps, Bool.and_eq_true]
  exact fun h => ⟨ReductionDsl.Comp.allOps_of_allOpsE hpq _ h.1,
    ReductionDsl.Comp.allOps_of_allOpsE hpq _ h.2.1, ReductionDsl.Comp.allOps_of_allOpsE hpq _ h.2.2⟩

theorem _root_.ReductionDsl.TwoStageCostedReduction.allOps_of_allOpsE {pe : OpArgPred O}
    {p : O.Op → Bool}
    (hpq : ∀ {Γ : List (Ty S)} (o : O.Op) (a : Expr O Γ (O.dom o)), pe o a = true → p o = true)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) :
    R.allOpsE pe = true → R.allOps p = true := by
  simp only [ReductionDsl.TwoStageCostedReduction.allOpsE,
    _root_.ReductionDsl.TwoStageCostedReduction.allOps, Bool.and_eq_true]
  exact fun h => ⟨ReductionDsl.Comp.allOps_of_allOpsE hpq _ h.1,
    ReductionDsl.Comp.allOps_of_allOpsE hpq _ h.2.1,
    ReductionDsl.Comp.allOps_of_allOpsE hpq _ h.2.2.1,
    ReductionDsl.Comp.allOps_of_allOpsE hpq _ h.2.2.2.1,
    ReductionDsl.Comp.allOps_of_allOpsE hpq _ h.2.2.2.2.1,
    ReductionDsl.Comp.allOps_of_allOpsE hpq _ h.2.2.2.2.2⟩

/-- The immediate operand of an operator node satisfies `Ty.FixFits F` (vacuous for other nodes). -/
@[expose] def _root_.ReductionDsl.Expr.ChildFits (F : ReductionDsl.Ty.Fix S) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Env Γ → Prop
  | _, _, .op o b, ρ => (O.dom o).FixFits F (b.eval ρ)
  | _, _, _, _ => True

/-- Operator nodes admitted by `pe` map `Ty.FixFits F` operands (with `ChildFits`) to `FixFits` outputs. -/
@[expose] def OpsFixHonestOnE (O : Ops S) (F : ReductionDsl.Ty.Fix S) (pe : OpArgPred O) : Prop :=
  ∀ {Γ : List (Ty S)} (o : O.Op) (a : Expr O Γ (O.dom o)) (ρ : Env Γ), pe o a = true →
    (O.dom o).FixFits F (a.eval ρ) → a.ChildFits F ρ → (O.cod o).FixFits F (O.eval o (a.eval ρ))

end ArgOps

section ExprComp

variable {S : Sig} {O : Ops S} {F : ReductionDsl.Ty.Fix S} {pe : OpArgPred O}

private theorem foldr_fixFits {α β : Type} (P : β → Prop) (Q : α → Prop) (f : α → β → β)
    (hf : ∀ x b, Q x → P b → P (f x b)) :
    ∀ (l : List α) (z : β), (∀ x ∈ l, Q x) → P z → P (l.foldr f z)
  | [], _, _, hz => hz
  | x :: l, z, hl, hz =>
    hf x _ (hl x (by simp)) (foldr_fixFits P Q f hf l z (fun y hy => hl y (by simp [hy])) hz)

private theorem expr_fixFits_eval_child (hN : F.natBits = Option.none) (hO : OpsFixHonestOnE O F pe)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    e.allOpsE pe = true → ∀ ρ : Env Γ, ReductionDsl.Env.FixFits F ρ →
      t.FixFits F (e.eval ρ) ∧ e.ChildFits F ρ := by
  induction e with
  | var v => exact fun _ ρ hρ => ⟨fixFits_get ρ v hρ, trivial⟩
  | unit | bool | lt | eqN | not | and | anyB | none => exact fun _ _ _ => ⟨trivial, trivial⟩
  | nat | add | sub | mulK | divK | modK | len => exact fun _ _ _ => ⟨fixFits_nat hN _, trivial⟩
  | nil => exact fun _ _ _ => ⟨by simp [ReductionDsl.Expr.eval, ReductionDsl.Ty.FixFits], trivial⟩
  | fst _ ih => exact fun he ρ hρ => ⟨(ih he ρ hρ).1.1, trivial⟩
  | snd _ ih => exact fun he ρ hρ => ⟨(ih he ρ hρ).1.2, trivial⟩
  | inl _ ih | inr _ ih | some _ ih => exact fun he ρ hρ => ⟨(ih he ρ hρ).1, trivial⟩
  | tconst _ ih => exact fun he ρ hρ => ⟨fun _ => (ih he ρ hρ).1, trivial⟩
  | pair _ _ iha ihb =>
    intro he ρ hρ; simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    exact ⟨⟨(iha he.1 ρ hρ).1, (ihb he.2 ρ hρ).1⟩, trivial⟩
  | ite _ _ _ _ iha ihb =>
    intro he ρ hρ; simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    refine ⟨?_, trivial⟩; simp only [ReductionDsl.Expr.eval]
    split
    · exact (iha he.2.1 ρ hρ).1
    · exact (ihb he.2.2 ρ hρ).1
  | caseOpt _ _ _ ihe ihn ihs =>
    intro he ρ hρ; simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    have hx := (ihe he.1 ρ hρ).1; refine ⟨?_, trivial⟩; simp only [ReductionDsl.Expr.eval]
    split
    · exact (ihn he.2.1 ρ hρ).1
    · next x hx' => rw [hx'] at hx; exact (ihs he.2.2 _ (ffCons hx hρ)).1
  | caseSum _ _ _ ihe ihl ihr =>
    intro he ρ hρ; simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    have hx := (ihe he.1 ρ hρ).1; refine ⟨?_, trivial⟩; simp only [ReductionDsl.Expr.eval]
    split
    · next x hx' => rw [hx'] at hx; exact (ihl he.2.1 _ (ffCons hx hρ)).1
    · next x hx' => rw [hx'] at hx; exact (ihr he.2.2 _ (ffCons hx hρ)).1
  | letE _ _ ihe ihb =>
    intro he ρ hρ; simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    exact ⟨(ihb he.2 _ (ffCons (ihe he.1 ρ hρ).1 hρ)).1, trivial⟩
  | op o a iha =>
    intro he ρ hρ; simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    obtain ⟨h1, h2⟩ := iha he.2 ρ hρ; exact ⟨hO o a ρ he.1 h1 h2, h1⟩
  | cons _ _ ihx ihl =>
    intro he ρ hρ; simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    refine ⟨fun y hy => ?_, trivial⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact (ihx he.1 ρ hρ).1
    · exact (ihl he.2 ρ hρ).1 y hy
  | take _ _ _ ihl =>
    intro he ρ hρ; simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    exact ⟨fun y hy => (ihl he.2 ρ hρ).1 y (List.mem_of_mem_take hy), trivial⟩
  | appendL _ _ _ iha ihb =>
    intro he ρ hρ; simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    refine ⟨fun y hy => ?_, trivial⟩
    rcases List.mem_append.1 (List.mem_of_mem_take hy) with hy | hy
    · exact (iha he.1 ρ hρ).1 y hy
    · exact (ihb he.2 ρ hρ).1 y hy
  | findB K l q ihl _ =>
    intro he ρ hρ; simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    refine ⟨?_, trivial⟩; simp only [ReductionDsl.Expr.eval]
    cases h : ((l.eval ρ).take K).find? (fun x => q.eval (.cons x ρ)) with
    | none => trivial
    | some v => exact (ihl he.1 ρ hρ).1 v (List.mem_of_mem_take (List.mem_of_find?_eq_some h))
  | mapB _ _ _ ihl ihf =>
    intro he ρ hρ; simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    refine ⟨fun y hy => ?_, trivial⟩
    simp only [ReductionDsl.Expr.eval, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (ihf he.2 _ (ffCons ((ihl he.1 ρ hρ).1 x (List.mem_of_mem_take hx)) hρ)).1
  | foldrB _ _ _ _ ihl ihz ihf =>
    intro he ρ hρ; simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    refine ⟨?_, trivial⟩; simp only [ReductionDsl.Expr.eval]
    exact foldr_fixFits (ReductionDsl.Ty.FixFits F _) (ReductionDsl.Ty.FixFits F _) _
      (fun _ _ hx hb => (ihf he.2.2 _ (ffCons hx (ffCons hb hρ))).1) _ _
      (fun x hx => (ihl he.1 ρ hρ).1 x (List.mem_of_mem_take hx)) (ihz he.2.1 ρ hρ).1
  | tget _ _ ihm _ =>
    intro he ρ hρ; simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    exact ⟨(ihm he.1 ρ hρ).1 _, trivial⟩
  | tset _ _ _ ihm _ iha =>
    intro he ρ hρ; simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    refine ⟨fun j => ?_, trivial⟩; simp only [ReductionDsl.Expr.eval]
    split
    · exact (iha he.2.2 ρ hρ).1
    · exact (ihm he.1 ρ hρ).1 j

private theorem expr_fixFits_eval (hN : F.natBits = Option.none) (hO : OpsFixHonestOnE O F pe)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : e.allOpsE pe = true) (ρ : Env Γ)
    (hρ : ReductionDsl.Env.FixFits F ρ) : t.FixFits F (e.eval ρ) :=
  (expr_fixFits_eval_child hN hO e he ρ hρ).1

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem comp_fixFits_eval_when (hN : F.natBits = Option.none) (hO : OpsFixHonestOnE O F pe)
    (hS : SampFixHonest I.smp F) (aB : ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    c.allOpsE pe = true → ∀ ρ : Env Γ, ReductionDsl.Env.FixFits F ρ →
      ∀ y ∈ supportWhen (I.AnswerOk F aB) (c.eval ρ), t.FixFits F y := by
  induction c with
  | ret e =>
    intro he ρ hρ y hy; simp only [ReductionDsl.Comp.eval, mem_supportWhen_pure_iff] at hy
    subst hy; exact expr_fixFits_eval hN hO e he ρ hρ
  | bind _ _ ihc ihk =>
    intro he ρ hρ y hy; simp only [ReductionDsl.Comp.allOpsE, Bool.and_eq_true] at he
    simp only [ReductionDsl.Comp.eval, mem_supportWhen_bind_iff] at hy
    obtain ⟨x, hx, hy⟩ := hy
    exact ihk he.2 _ (ffCons (ihc he.1 ρ hρ x hx) hρ) y hy
  | ite _ _ _ ihc ihd =>
    intro he ρ hρ y hy; simp only [ReductionDsl.Comp.allOpsE, Bool.and_eq_true] at he
    simp only [ReductionDsl.Comp.eval] at hy
    split at hy
    · exact ihc he.2.1 ρ hρ y hy
    · exact ihd he.2.2 ρ hρ y hy
  | caseOpt e _ _ ihn ihs =>
    intro he ρ hρ y hy; simp only [ReductionDsl.Comp.allOpsE, Bool.and_eq_true] at he
    have hx := expr_fixFits_eval hN hO e he.1 ρ hρ; simp only [ReductionDsl.Comp.eval] at hy
    split at hy
    · exact ihn he.2.1 ρ hρ y hy
    · next x hx' => rw [hx'] at hx; exact ihs he.2.2 _ (ffCons hx hρ) y hy
  | caseSum e _ _ ihl ihr =>
    intro he ρ hρ y hy; simp only [ReductionDsl.Comp.allOpsE, Bool.and_eq_true] at he
    have hx := expr_fixFits_eval hN hO e he.1 ρ hρ; simp only [ReductionDsl.Comp.eval] at hy
    split at hy
    · next x hx' => rw [hx'] at hx; exact ihl he.2.1 _ (ffCons hx hρ) y hy
    · next x hx' => rw [hx'] at hx; exact ihr he.2.2 _ (ffCons hx hρ) y hy
  | sample s e =>
    intro he ρ hρ y hy
    exact hS s _ (expr_fixFits_eval hN hO e he ρ hρ) y
      (I.support_liftP_subset _ (supportWhen_subset_support _ _ hy))
  | query g e =>
    intro _ ρ _ y hy
    simp only [ReductionDsl.Comp.eval, mem_supportWhen_map_iff, mem_supportWhen_query_iff] at hy
    obtain ⟨u, hu, rfl⟩ := hy; exact hu.2 g (e.eval ρ) rfl
  | iter n e body ihb =>
    intro he ρ hρ y hy; simp only [ReductionDsl.Comp.allOpsE, Bool.and_eq_true] at he
    exact iterM_fits_when (I.AnswerOk F aB) (fun _ a => ReductionDsl.Ty.FixFits F _ a) 0
      (fun a => body.eval (.cons a ρ)) (fun _ a ha y hy => ihb he.2 _ (ffCons ha hρ) y hy)
      n 0 (e.eval ρ) (expr_fixFits_eval hN hO e he.1 ρ hρ) y hy
  | findM _ l _ _ =>
    intro he ρ hρ y hy; simp only [ReductionDsl.Comp.allOpsE, Bool.and_eq_true] at he
    rcases y with _ | v
    · trivial
    · exact expr_fixFits_eval hN hO l he.1 ρ hρ v
        (List.mem_of_mem_take (findML_mem _ _ v (supportWhen_subset_support _ _ hy)))
  | anyM => intros; trivial
  | mapM _ l _ ihf =>
    intro he ρ hρ y hy; simp only [ReductionDsl.Comp.allOpsE, Bool.and_eq_true] at he
    have hl := expr_fixFits_eval hN hO l he.1 ρ hρ
    obtain ⟨-, hm⟩ := mapML_mem_when (I.AnswerOk F aB) _ _ y hy
    intro z hz; obtain ⟨x, hx, hz⟩ := hm z hz
    exact ihf he.2 _ (ffCons (hl x (List.mem_of_mem_take hx)) hρ) z hz
  | consumeFirstM _ l _ mk _ =>
    intro he ρ hρ y hy; simp only [ReductionDsl.Comp.allOpsE, Bool.and_eq_true] at he
    have hl := expr_fixFits_eval hN hO l he.1 ρ hρ
    obtain ⟨-, hm⟩ := consumeFirstML_mem _ _ _ y (supportWhen_subset_support _ _ hy)
    refine ⟨trivial, fun z hz => ?_⟩
    obtain ⟨x, hx, rfl | rfl⟩ := hm z hz
    · exact hl _ (List.mem_of_mem_take hx)
    · exact expr_fixFits_eval hN hO mk he.2.2 _ (ffCons (hl x (List.mem_of_mem_take hx)) hρ)
  | foldM K l z f ihf =>
    intro he ρ hρ y hy; simp only [ReductionDsl.Comp.allOpsE, Bool.and_eq_true] at he
    exact foldML_fits_when (I.AnswerOk F aB) (fun _ b => ReductionDsl.Ty.FixFits F _ b)
      (ReductionDsl.Ty.FixFits F _) 0 (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (fun _ _ _ hx hb b' hb' => ihf he.2.2 _ (ffCons hx (ffCons hb hρ)) b' hb')
      ((l.eval ρ).take K) 0 (z.eval ρ)
      (fun x hx => expr_fixFits_eval hN hO l he.1 ρ hρ x (List.mem_of_mem_take hx))
      (expr_fixFits_eval hN hO z he.2.1 ρ hρ) y hy

end ExprComp

section Runs

variable {S : Sig} {O : Ops S} {F : ReductionDsl.Ty.Fix S} {pe : OpArgPred O}
  {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type} {G : OracleSpec κ} {C : GameCodec S G}

private theorem agqf_inl {α : Type} {n : unifSpec.Domain}
    {mx : unifSpec.Range n → OracleComp (unifSpec + G) α}
    (h : AllGameQueriesFixFits F C (liftM (OracleSpec.query (spec := unifSpec + G) (.inl n)) >>= mx))
    (u : unifSpec.Range n) : AllGameQueriesFixFits F C (mx u) := by
  unfold AllGameQueriesFixFits at h ⊢; rw [construct_query_bind] at h; exact h u

private theorem agqf_inr {α : Type} {t : κ} {mx : G t → OracleComp (unifSpec + G) α}
    (h : AllGameQueriesFixFits F C (liftM (OracleSpec.query (spec := unifSpec + G) (.inr t)) >>= mx)) :
    C.Q.FixFits F (C.qenc t) ∧ ∀ u, AllGameQueriesFixFits F C (mx u) := by
  simpa [AllGameQueriesFixFits, construct_query_bind] using h

private theorem fixFits_simulateQ_when {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G C rIn aIn aOut out)
    (hN : F.natBits = Option.none) (hO : OpsFixHonestOnE O F pe) (hS : SampFixHonest I.smp F)
    (aB : ℕ) (hH : R.handle.allOpsE pe = true) :
    ∀ {α : Type} {oa : OracleComp (unifSpec + G) α},
      AllGameQueriesFixFits F C oa → ∀ (s : R.σ.denote), R.σ.FixFits F s →
        ∀ r ∈ supportWhen (I.AnswerOk F aB) ((simulateQ R.impl oa).run s), R.σ.FixFits F r.2 := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _ s hs r hr; simp only [simulateQ_pure, StateT.run_pure, mem_supportWhen_pure_iff] at hr
    subst hr; exact hs
  | query_bind q _ ih =>
    intro hfit s hs r hr
    rw [run_simulateQ_query_bind, mem_supportWhen_bind_iff] at hr
    obtain ⟨⟨v, s'⟩, hstep, hr⟩ := hr
    cases q with
    | inl _ =>
      simp only [ReductionDsl.CostedReduction.impl, handlerImpl, StateT.run_lift,
        mem_supportWhen_bind_iff, mem_supportWhen_pure_iff] at hstep
      obtain ⟨_, -, hvs⟩ := hstep; cases hvs; exact ih v (agqf_inl hfit v) s hs r hr
    | inr t =>
      obtain ⟨htFit, hmxFit⟩ := agqf_inr hfit
      simp only [ReductionDsl.CostedReduction.impl, handlerImpl, StateT.run_mk,
        mem_supportWhen_bind_iff, mem_supportWhen_pure_iff] at hstep
      obtain ⟨⟨ans, s₁⟩, hstep, hvs⟩ := hstep; cases hvs
      exact ih (C.rdec t ans) (hmxFit _) s₁
        (comp_fixFits_eval_when hN hO hS aB R.handle hH _ (ffCons hs (ffCons htFit ffNil)) _ hstep).2 r hr

private theorem runFuel_fixFits_when {σ : Ty S} (h : Comp O I [σ, C.Q] (.prod C.R σ))
    (hN : F.natBits = Option.none) (hO : OpsFixHonestOnE O F pe) (hS : SampFixHonest I.smp F)
    (aB : ℕ) (hH : h.allOpsE pe = true) {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α)
    (hfit : AllGameQueriesFixFits F C oa) :
    ∀ (fuel : ℕ) (s : σ.denote), σ.FixFits F s →
      ∀ r ∈ supportWhen (I.AnswerOk F aB) (runFuel h dflt oa fuel s), σ.FixFits F r.2 := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _ s hs r hr; simp only [runFuel, construct_pure, mem_supportWhen_pure_iff] at hr
    subst hr; exact hs
  | query_bind q _ ih =>
    intro fuel s hs r hr
    cases q with
    | inl _ =>
      simp only [runFuel, construct_query_bind, mem_supportWhen_bind_iff] at hr
      obtain ⟨u, -, hr⟩ := hr; exact ih u (agqf_inl hfit u) fuel s hs r hr
    | inr t =>
      obtain ⟨htFit, hmxFit⟩ := agqf_inr hfit
      cases fuel with
      | zero =>
        simp only [runFuel, construct_query_bind, mem_supportWhen_pure_iff] at hr; subst hr; exact hs
      | succ f =>
        simp only [runFuel, construct_query_bind, mem_supportWhen_bind_iff] at hr
        obtain ⟨⟨v, s'⟩, hstep, hr⟩ := hr
        exact ih (C.rdec t v) (hmxFit _) f s'
          (comp_fixFits_eval_when hN hO hS aB h hH _ (ffCons hs (ffCons htFit ffNil)) _ hstep).2 r hr

private def MidFixFitsWhen {α : Type} (F : ReductionDsl.Ty.Fix S) (C : GameCodec S G)
    (π σ ch : Ty S) : Mid G α π.denote σ.denote ch.denote → Prop
  | .done _ s => σ.FixFits F s
  | .paused _ c p s k => ch.FixFits F c ∧ π.FixFits F p ∧ σ.FixFits F s ∧ ∀ u, AllGameQueriesFixFits F C (k u)

private theorem fixFits_run1_when {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (hN : F.natBits = Option.none) (hO : OpsFixHonestOnE O F pe) (hS : SampFixHonest I.smp F)
    (aB : ℕ) (hH : R.handlePre.allOpsE pe = true) {α : Type} (dflt : α)
    (oa : OracleComp (unifSpec + G) α) (hfit : AllGameQueriesFixFits F C oa) :
    ∀ (fuel : ℕ) (s : R.σ.denote), R.σ.FixFits F s →
      ∀ m ∈ supportWhen (I.AnswerOk F aB) (R.run1 dflt oa fuel s), MidFixFitsWhen F C R.π R.σ ch m := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _ s hs m hm
    simp only [ReductionDsl.TwoStageCostedReduction.run1, construct_pure, mem_supportWhen_pure_iff] at hm
    subst hm; exact hs
  | query_bind q _ ih =>
    intro fuel s hs m hm
    cases q with
    | inl _ =>
      simp only [ReductionDsl.TwoStageCostedReduction.run1, construct_query_bind, mem_supportWhen_bind_iff] at hm
      obtain ⟨u, -, hm⟩ := hm; exact ih u (agqf_inl hfit u) fuel s hs m hm
    | inr t =>
      obtain ⟨htFit, hmxFit⟩ := agqf_inr hfit
      cases fuel with
      | zero =>
        simp only [ReductionDsl.TwoStageCostedReduction.run1, construct_query_bind, mem_supportWhen_pure_iff] at hm
        subst hm; exact hs
      | succ f =>
        simp only [ReductionDsl.TwoStageCostedReduction.run1, construct_query_bind, mem_supportWhen_bind_iff] at hm
        obtain ⟨res, hstep, hm⟩ := hm
        have hres := comp_fixFits_eval_when hN hO hS aB R.handlePre hH _ (ffCons hs (ffCons htFit ffNil)) res hstep
        rcases res with ⟨v, s'⟩ | ⟨_, _, _⟩
        · exact ih (C.rdec t v) (hmxFit _) f s' hres.2 m hm
        · simp only [mem_supportWhen_pure_iff] at hm; subst hm; exact ⟨hres.1, hres.2.1, hres.2.2, hmxFit⟩

/-- Fixed-width counterpart of `CostedReduction.RunFits` from fix-honest tables. -/
theorem _root_.ReductionDsl.CostedReduction.runFixFits_of {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G C rIn aIn aOut out)
    (hN : F.natBits = Option.none) (hO : OpsFixHonestOnE O F pe) (hS : SampFixHonest I.smp F)
    (hR : R.allOpsE pe = true) (hA : ∀ v : aOut.denote, aOut.FixFits F v) (B : ℕ)
    {A : aIn.denote → OracleComp (unifSpec + G) aOut.denote}
    (hfix : ∀ a, AllGameQueriesFixFits F C (A a)) {x : rIn.denote} (hx : rIn.FixFits F x) :
    R.RunFixFits F B A x := by
  simp only [ReductionDsl.CostedReduction.allOpsE, Bool.and_eq_true] at hR
  obtain ⟨hI, hH, hF⟩ := hR
  have hInit : ∀ r0 ∈ supportWhen (I.AnswerOk F B) (R.init.eval (.cons x .nil)),
      aIn.FixFits F r0.1 ∧ R.σ.FixFits F r0.2 := fun r0 hr0 =>
    comp_fixFits_eval_when hN hO hS B R.init hI _ (ffCons hx ffNil) r0 hr0
  refine ⟨fun y hy => ?_, fun r0 hr0 => ⟨(hInit r0 hr0).1, (hInit r0 hr0).2, fun r1 hr1 =>
    ⟨hA r1.1, fixFits_simulateQ_when R hN hO hS B hH (hfix r0.1) r0.2 (hInit r0 hr0).2 r1 hr1⟩⟩⟩
  simp only [ReductionDsl.CostedReduction.eval, mem_supportWhen_bind_iff] at hy
  obtain ⟨⟨a, s₀⟩, hs₀, ⟨b, s₁⟩, hs₁, hy⟩ := hy
  have h₁ := fixFits_simulateQ_when R hN hO hS B hH (hfix a) s₀ (hInit _ hs₀).2 _ hs₁
  exact comp_fixFits_eval_when hN hO hS B R.finish hF _ (ffCons h₁ (ffCons (hA b) ffNil)) y hy

/-- Fixed-width counterpart of `TwoStageCostedReduction.RunFits` from fix-honest tables. -/
theorem _root_.ReductionDsl.TwoStageCostedReduction.runFixFits_of {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (hN : F.natBits = Option.none) (hO : OpsFixHonestOnE O F pe) (hS : SampFixHonest I.smp F)
    (hR : R.allOpsE pe = true) (hA : ∀ v : aOut.denote, aOut.FixFits F v) (B fuel : ℕ)
    (dflt : aOut.denote) {A : aIn.denote → OracleComp (unifSpec + G) aOut.denote}
    (hfix : ∀ a, AllGameQueriesFixFits F C (A a)) {x : rIn.denote} (hx : rIn.FixFits F x) :
    R.RunFixFits F B fuel dflt A x := by
  simp only [ReductionDsl.TwoStageCostedReduction.allOpsE, Bool.and_eq_true] at hR
  obtain ⟨hI, hPre, hPost, hCh, hRes, hFin⟩ := hR
  have hInit : ∀ r0 ∈ supportWhen (I.AnswerOk F B) (R.init.eval (.cons x .nil)),
      aIn.FixFits F r0.1 ∧ R.σ.FixFits F r0.2 := fun r0 hr0 =>
    comp_fixFits_eval_when hN hO hS B R.init hI _ (ffCons hx ffNil) r0 hr0
  refine ⟨hInit, ?_⟩
  rintro ⟨c0, m⟩ hcm
  simp only [ReductionDsl.TwoStageCostedReduction.eval1, mem_supportWhen_bind_iff] at hcm
  obtain ⟨⟨a, s₀⟩, hs₀, m', hm', hcm⟩ := hcm
  have hMid := fixFits_run1_when R hN hO hS B hPre dflt (A a) (hfix a) fuel s₀ (hInit _ hs₀).2 m' hm'
  have hOut : ch.FixFits F c0 ∧ m = m' := by
    cases m' with
    | done b s' =>
      simp only [mem_supportWhen_bind_iff, mem_supportWhen_pure_iff] at hcm
      obtain ⟨_, hc, hc0⟩ := hcm; cases hc0
      exact ⟨comp_fixFits_eval_when hN hO hS B R.chDone hCh _ (ffCons hMid (ffCons (hA b) ffNil)) _ hc, rfl⟩
    | paused _ _ _ _ _ => simp only [mem_supportWhen_pure_iff] at hcm; cases hcm; exact ⟨hMid.1, rfl⟩
  obtain ⟨hc0, rfl⟩ := hOut
  refine ⟨hc0, ?_, fun y _ hyF => ⟨?_, fun z hz => ?_⟩⟩
  · cases m with
    | done b _ => exact ⟨hA b, hMid⟩
    | paused _ _ _ _ _ => exact ⟨hMid.1, hMid.2.1, hMid.2.2.1⟩
  · cases m with
    | done _ _ => trivial
    | paused t _ _ _ k =>
      intro r hr
      have hres := comp_fixFits_eval_when hN hO hS B R.resume hRes _
        (ffCons hMid.2.2.1 (ffCons hMid.2.1 (ffCons hyF ffNil))) r hr
      exact ⟨hres.1, hres.2, fun r2 hr2 => ⟨hA r2.1,
        runFuel_fixFits_when R.handlePost hN hO hS B hPost dflt (k (C.rdec t r.1))
          (hMid.2.2.2 _) fuel r.2 hres.2 r2 hr2⟩⟩
  · cases m with
    | done b _ =>
      simp only [ReductionDsl.TwoStageCostedReduction.eval2, pure_bind] at hz
      exact comp_fixFits_eval_when hN hO hS B R.finish hFin _ (ffCons hMid (ffCons (hA b) (ffCons hyF ffNil))) z hz
    | paused t _ _ _ k =>
      simp only [ReductionDsl.TwoStageCostedReduction.eval2, mem_supportWhen_bind_iff] at hz
      obtain ⟨⟨v, s₁⟩, hres, ⟨b, s₂⟩, hrun, hz⟩ := hz
      have hs₁ := (comp_fixFits_eval_when hN hO hS B R.resume hRes _
        (ffCons hMid.2.2.1 (ffCons hMid.2.1 (ffCons hyF ffNil))) (v, s₁) hres).2
      have hs₂ := runFuel_fixFits_when R.handlePost hN hO hS B hPost dflt (k (C.rdec t v))
        (hMid.2.2.2 _) fuel s₁ hs₁ (b, s₂) hrun
      exact comp_fixFits_eval_when hN hO hS B R.finish hFin _ (ffCons hs₂ (ffCons (hA b) (ffCons hyF ffNil))) z hz

end Runs

end Computational.Proofs.ReductionDsl.RunFixFits
