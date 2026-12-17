/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux  -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.CostAlg.IoWork  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.CostAlg.Work  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQueryRest  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.BlobAIQ
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Mathlib.Order.Lattice.Nat

/-!
# Shared Core `dynX`, `compUnInl`, `inlR`, `OpFreeExpr`, & `renameM` Transport (`AutoCompHaltedPrefixDynXCoreBase`)

Consolidates generic dynamic site-work (`dynX`), `exprWork`, `wireEval`, `OpFreeExpr`,
`compUnInl`, `Comp.inlR`, and `Comp.renameM` transport lemmas across Form1 composition proofs.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase

open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var anyML consumeFirstML findML foldML
  get_liftRen iterM liftRen mapML)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castExpr)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renExpr)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls foldrAll)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ SampQTbl TEmbed
  guardQ liftE qFree simulateQ_anyML simulateQ_consumeFirstML simulateQ_findML simulateQ_foldML
  simulateQ_iterM simulateQ_mapML)
open Computational.Proofs.WordRAM.Compile.BlobAIQ (mem_gsupp_bind_of)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (loopX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp wireCoins wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compUnInl exprUnInl)

theorem foldrAll_true {α β : Type} (f : α → β → β) {P : α → β → Prop} (hP : ∀ x b, P x b) :
    ∀ (xs : List α) (z : β), foldrAll f P xs z
  | [], _ => trivial
  | x :: xs, z => ⟨hP x _, foldrAll_true f hP xs z⟩

private theorem foldrX_congr_local {α β : Type} {f₁ f₂ : α → β → β} {g₁ g₂ : α → β → ℕ}
    (hf : ∀ x acc, f₁ x acc = f₂ x acc) (hg : ∀ x acc, g₁ x acc = g₂ x acc) :
    ∀ (xs : List α) (z : β), foldrX f₁ g₁ xs z = foldrX f₂ g₂ xs z
  | [], _ => rfl
  | x :: xs, z => by
      have hfoldr : xs.foldr f₁ z = xs.foldr f₂ z := by
        induction xs with | nil => rfl | cons y ys ih => simp only [List.foldr_cons, ih, hf]
      simp only [foldrX, hfoldr, hg, foldrX_congr_local hf hg xs z]

theorem foldrX_zero {α β : Type} (f : α → β → β) :
    ∀ (xs : List α) (z : β), foldrX f (fun _ _ => 0) xs z = 0
  | [], _ => rfl
  | _ :: xs, z => by simp [foldrX, foldrX_zero f xs z]

section CoreBase
variable {S₀ : Sig}

theorem exprCalls_true_all {O : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
      ExprCalls (fun _ _ => True) e ρ
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op _ a, ρ => ⟨exprCalls_true_all a ρ, trivial⟩
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ
  | _, _, .some a, ρ | _, _, .len a, ρ | _, _, .tconst a, ρ => exprCalls_true_all a ρ
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ =>
      ⟨exprCalls_true_all a ρ, exprCalls_true_all b ρ⟩
  | _, _, .letE a b, ρ => ⟨exprCalls_true_all a ρ, exprCalls_true_all b (.cons (a.eval ρ) ρ)⟩
  | _, _, .ite c a b, ρ | _, _, .tset c a b, ρ =>
      ⟨exprCalls_true_all c ρ, exprCalls_true_all a ρ, exprCalls_true_all b ρ⟩
  | _, _, .caseOpt e n s, ρ => ⟨exprCalls_true_all e ρ, by
      cases e.eval ρ with
      | none => exact exprCalls_true_all n ρ
      | some v => exact exprCalls_true_all s (.cons v ρ)⟩
  | _, _, .caseSum e l r, ρ => ⟨exprCalls_true_all e ρ, by
      cases e.eval ρ with
      | inl a => exact exprCalls_true_all l (.cons a ρ)
      | inr b => exact exprCalls_true_all r (.cons b ρ)⟩
  | _, _, .findB _ l q, ρ | _, _, .anyB _ l q, ρ | _, _, .mapB _ l q, ρ =>
      ⟨exprCalls_true_all l ρ, fun x _ => exprCalls_true_all q (.cons x ρ)⟩
  | _, _, .foldrB _ l z f, ρ =>
      ⟨exprCalls_true_all l ρ, exprCalls_true_all z ρ,
        foldrAll_true _ (fun x acc => exprCalls_true_all f (.cons x (.cons acc ρ))) _ _⟩

theorem sitesOK_true_all {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      SitesOK A (fun _ _ => True) cm ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => trivial
  | _, _, .bind c k, ρ => ⟨sitesOK_true_all A c ρ, fun x _ => sitesOK_true_all A k (.cons x ρ)⟩
  | _, _, .ite _ c d, ρ => ⟨trivial, fun _ => sitesOK_true_all A c ρ, fun _ => sitesOK_true_all A d ρ⟩
  | _, _, .caseOpt e n s, ρ => ⟨trivial, by
      cases e.eval ρ with
      | none => exact sitesOK_true_all A n ρ
      | some v => exact sitesOK_true_all A s (.cons v ρ)⟩
  | _, _, .caseSum e l r, ρ => ⟨trivial, by
      cases e.eval ρ with
      | inl a => exact sitesOK_true_all A l (.cons a ρ)
      | inr b => exact sitesOK_true_all A r (.cons b ρ)⟩
  | _, _, .iter _ _ body, ρ => ⟨trivial, fun _ _ a _ => sitesOK_true_all A body (.cons a ρ)⟩
  | _, _, .findM _ _ p, ρ | _, _, .anyM _ _ p, ρ | _, _, .mapM _ _ p, ρ =>
      ⟨trivial, fun x _ => sitesOK_true_all A p (.cons x ρ)⟩
  | _, _, .consumeFirstM _ _ p _, ρ =>
      ⟨trivial, fun x _ => ⟨sitesOK_true_all A p (.cons x ρ), trivial⟩⟩
  | _, _, .foldM _ _ _ f, ρ =>
      ⟨trivial, trivial, fun _ _ x _ acc _ => sitesOK_true_all A f (.cons x (.cons acc ρ))⟩

@[expose] def siteDInl {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (W : SiteD O₁ I) : SiteD (Ops.sum O₁ O₂) I where
  f o x := match o, x with | .inl o₁, x => W.f o₁ x | .inr _, _ => 0
  s := W.s
  q := W.q

private theorem exprUnInl_eval' {O₁ O₂ : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr (Ops.sum O₁ O₂) Γ t)
      (h : ExprOps IsInlOp e) (ρ : Env Γ), (exprUnInl e h).eval ρ = e.eval ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => rfl
  | _, _, .op (Sum.inl o₁) a, h, ρ =>
      congrArg (O₁.eval o₁) (exprUnInl_eval' (t := O₁.dom o₁) a h.2 ρ)
  | _, _, .op (Sum.inr _) _, h, _ => nomatch h.1
  | _, _, .mulK _ a, h, ρ | _, _, .divK _ a, h, ρ | _, _, .modK _ a, h, ρ | _, _, .not a, h, ρ
  | _, _, .fst a, h, ρ | _, _, .snd a, h, ρ | _, _, .inl a, h, ρ | _, _, .inr a, h, ρ
  | _, _, .some a, h, ρ | _, _, .len a, h, ρ | _, _, .tconst a, h, ρ => by
      simp [exprUnInl, Expr.eval, exprUnInl_eval' a h ρ]
  | _, _, .add a b, h, ρ | _, _, .sub a b, h, ρ | _, _, .lt a b, h, ρ | _, _, .eqN a b, h, ρ
  | _, _, .and a b, h, ρ | _, _, .pair a b, h, ρ | _, _, .cons a b, h, ρ | _, _, .take a b, h, ρ
  | _, _, .appendL _ a b, h, ρ | _, _, .tget a b, h, ρ => by
      simp [exprUnInl, Expr.eval, exprUnInl_eval' a h.1 ρ, exprUnInl_eval' b h.2 ρ]
  | _, _, .letE a b, h, ρ => by
      simp [exprUnInl, Expr.eval, exprUnInl_eval' a h.1 ρ, exprUnInl_eval' b h.2]
  | _, _, .ite c a b, h, ρ | _, _, .tset c a b, h, ρ => by
      simp [exprUnInl, Expr.eval, exprUnInl_eval' c h.1 ρ, exprUnInl_eval' a h.2.1 ρ,
        exprUnInl_eval' b h.2.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [exprUnInl, Expr.eval, exprUnInl_eval' e h.1 ρ]
      cases e.eval ρ <;> simp [exprUnInl_eval' n h.2.1 ρ, exprUnInl_eval' s h.2.2]
  | _, _, .caseSum e l r, h, ρ => by
      simp only [exprUnInl, Expr.eval, exprUnInl_eval' e h.1 ρ]
      cases e.eval ρ <;> simp [exprUnInl_eval' l h.2.1, exprUnInl_eval' r h.2.2]
  | _, _, .findB _ l p, h, ρ | _, _, .anyB _ l p, h, ρ | _, _, .mapB _ l p, h, ρ => by
      simp only [exprUnInl, Expr.eval, exprUnInl_eval' l h.1 ρ]
      congr 1; funext x; exact exprUnInl_eval' p h.2 (.cons x ρ)
  | _, _, .foldrB _ l z f, h, ρ => by
      simp only [exprUnInl, Expr.eval, exprUnInl_eval' l h.1 ρ, exprUnInl_eval' z h.2.1 ρ]
      congr 1; funext x acc; exact exprUnInl_eval' f h.2.2 (.cons x (.cons acc ρ))

private theorem exprWork_exprUnInl {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (W : SiteD O₁ I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr (Ops.sum O₁ O₂) Γ t)
      (h : ExprOps IsInlOp e) (ρ : Env Γ),
      exprWork W.f (exprUnInl e h) ρ = exprWork (siteDInl W).f e ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => rfl
  | _, _, .op (Sum.inl o₁) a, h, ρ => by
      have h1 := exprWork_exprUnInl (t := O₁.dom o₁) W a h.2 ρ
      have h2 := exprUnInl_eval' (t := O₁.dom o₁) a h.2 ρ
      dsimp only [exprUnInl, exprWork, siteDInl, Ops.sum] at h1 h2 ⊢; rw [h1, h2]
      rfl
  | _, _, .op (Sum.inr _) _, h, _ => nomatch h.1
  | _, _, .mulK _ a, h, ρ | _, _, .divK _ a, h, ρ | _, _, .modK _ a, h, ρ | _, _, .not a, h, ρ
  | _, _, .fst a, h, ρ | _, _, .snd a, h, ρ | _, _, .inl a, h, ρ | _, _, .inr a, h, ρ
  | _, _, .some a, h, ρ | _, _, .len a, h, ρ | _, _, .tconst a, h, ρ =>
      exprWork_exprUnInl W a h ρ
  | _, _, .add a b, h, ρ | _, _, .sub a b, h, ρ | _, _, .lt a b, h, ρ | _, _, .eqN a b, h, ρ
  | _, _, .and a b, h, ρ | _, _, .pair a b, h, ρ | _, _, .cons a b, h, ρ | _, _, .take a b, h, ρ
  | _, _, .appendL _ a b, h, ρ | _, _, .tget a b, h, ρ => by
      simp only [exprUnInl, exprWork, exprWork_exprUnInl W a h.1 ρ, exprWork_exprUnInl W b h.2 ρ]
  | _, _, .letE a b, h, ρ => by
      simp only [exprUnInl, exprWork, exprWork_exprUnInl W a h.1 ρ, exprUnInl_eval' a h.1 ρ,
        exprWork_exprUnInl W b h.2]
  | _, _, .ite c a b, h, ρ | _, _, .tset c a b, h, ρ => by
      simp only [exprUnInl, exprWork, exprWork_exprUnInl W c h.1 ρ, exprWork_exprUnInl W a h.2.1 ρ,
        exprWork_exprUnInl W b h.2.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [exprUnInl, exprWork, exprUnInl_eval' e h.1 ρ, exprWork_exprUnInl W e h.1 ρ]
      cases e.eval ρ <;> simp [exprWork_exprUnInl W n h.2.1 ρ, exprWork_exprUnInl W s h.2.2]
  | _, _, .caseSum e l r, h, ρ => by
      simp only [exprUnInl, exprWork, exprUnInl_eval' e h.1 ρ, exprWork_exprUnInl W e h.1 ρ]
      cases e.eval ρ <;> simp [exprWork_exprUnInl W l h.2.1, exprWork_exprUnInl W r h.2.2]
  | _, _, .findB _ l p, h, ρ | _, _, .anyB _ l p, h, ρ | _, _, .mapB _ l p, h, ρ => by
      simp only [exprUnInl, exprWork, exprUnInl_eval' l h.1 ρ, exprWork_exprUnInl W l h.1 ρ]
      congr 1; unfold Computational.Proofs.ReductionDsl.CostAlg.Work.loopX; congr 1
      exact List.map_congr_left fun x _ => exprWork_exprUnInl W p h.2 (.cons x ρ)
  | _, _, .foldrB _ l z g, h, ρ => by
      simp only [exprUnInl, exprWork, exprUnInl_eval' l h.1 ρ, exprUnInl_eval' z h.2.1 ρ,
        exprWork_exprUnInl W l h.1 ρ, exprWork_exprUnInl W z h.2.1 ρ]
      congr 1
      exact foldrX_congr_local (fun x a => exprUnInl_eval' g h.2.2 (.cons x (.cons a ρ)))
        (fun x a => exprWork_exprUnInl W g h.2.2 (.cons x (.cons a ρ))) _ _

theorem wireEval_compUnInl' {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp (Ops.sum O₁ O₂) I Γ t)
      (h : CompOps IsInlOp cm) (ρ : Env Γ), wireEval (compUnInl cm h) ρ = wireEval cm ρ
  | _, _, .ret e, h, ρ => by simp [compUnInl, wireEval, exprUnInl_eval' e h ρ]
  | _, _, .bind c k, h, ρ => by
      simp only [compUnInl, wireEval, wireEval_compUnInl' c h.1 ρ]
      exact bind_congr fun x => wireEval_compUnInl' k h.2 (.cons x ρ)
  | _, _, .ite b c d, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_eval' b h.1 ρ]
      split <;> simp [wireEval_compUnInl' c h.2.1 ρ, wireEval_compUnInl' d h.2.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_eval' e h.1 ρ]
      cases e.eval ρ <;> simp [wireEval_compUnInl' n h.2.1 ρ, wireEval_compUnInl' s h.2.2]
  | _, _, .caseSum e l r, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_eval' e h.1 ρ]
      cases e.eval ρ <;> simp [wireEval_compUnInl' l h.2.1, wireEval_compUnInl' r h.2.2]
  | _, _, .sample _ e, h, ρ | _, _, .query _ e, h, ρ => by
      dsimp only [compUnInl, wireEval]; rw [exprUnInl_eval' e h ρ]
  | _, _, .iter _ e b, h, ρ | _, _, .findM _ e b, h, ρ | _, _, .anyM _ e b, h, ρ
  | _, _, .mapM _ e b, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_eval' e h.1 ρ]
      congr 1; funext x; exact wireEval_compUnInl' b h.2 (.cons x ρ)
  | _, _, .consumeFirstM _ l p mk, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_eval' l h.1 ρ]; congr 1
      · funext x; exact wireEval_compUnInl' p h.2.1 (.cons x ρ)
      · funext x; exact exprUnInl_eval' mk h.2.2 (.cons x ρ)
  | _, _, .foldM _ l z f, h, ρ => by
      simp only [compUnInl, wireEval, exprUnInl_eval' l h.1 ρ, exprUnInl_eval' z h.2.1 ρ]
      congr 1; funext x acc; exact wireEval_compUnInl' f h.2.2 (.cons x (.cons acc ρ))

theorem dynX_compUnInl {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (W : SiteD O₁ I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp (Ops.sum O₁ O₂) I Γ t)
      (h : CompOps IsInlOp cm) (ρ : Env Γ),
      dynX A W (compUnInl cm h) ρ = dynX A (siteDInl W) cm ρ
  | _, _, .ret e, h, ρ => exprWork_exprUnInl W e h ρ
  | _, _, .bind c k, h, ρ => by
      simp only [compUnInl, dynX, dynX_compUnInl A W c h.1 ρ, wireEval_compUnInl' c h.1 ρ]
      congr 3; funext x; exact dynX_compUnInl A W k h.2 (.cons x ρ)
  | _, _, .ite b c d, h, ρ => by
      simp only [compUnInl, dynX, exprWork_exprUnInl W b h.1 ρ, exprUnInl_eval' b h.1 ρ,
        dynX_compUnInl A W c h.2.1 ρ, dynX_compUnInl A W d h.2.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [compUnInl, dynX, exprWork_exprUnInl W e h.1 ρ, exprUnInl_eval' e h.1 ρ]
      cases e.eval ρ <;> simp [dynX_compUnInl A W n h.2.1 ρ, dynX_compUnInl A W s h.2.2]
  | _, _, .caseSum e l r, h, ρ => by
      simp only [compUnInl, dynX, exprWork_exprUnInl W e h.1 ρ, exprUnInl_eval' e h.1 ρ]
      cases e.eval ρ <;> simp [dynX_compUnInl A W l h.2.1, dynX_compUnInl A W r h.2.2]
  | _, _, .sample _ e, h, ρ | _, _, .query _ e, h, ρ => by
      simp only [compUnInl, dynX, exprWork_exprUnInl W e h ρ, exprUnInl_eval' e h ρ, siteDInl]
  | _, _, .iter _ e body, h, ρ => by
      have hb : (fun a => wireEval (compUnInl body h.2) (.cons a ρ)) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_compUnInl' body h.2 (.cons a ρ)
      simp only [compUnInl, dynX, exprWork_exprUnInl W e h.1 ρ, exprUnInl_eval' e h.1 ρ, hb]
      congr 3; ext v; simp only [Set.mem_ofPred_eq, dynX_compUnInl A W body h.2]
  | _, _, .findM _ l p, h, ρ | _, _, .anyM _ l p, h, ρ | _, _, .mapM _ l p, h, ρ => by
      simp only [compUnInl, dynX, exprWork_exprUnInl W l h.1 ρ, exprUnInl_eval' l h.1 ρ]
      congr 1; unfold loopX; congr 1
      exact List.map_congr_left fun x _ => dynX_compUnInl A W p h.2 (.cons x ρ)
  | _, _, .consumeFirstM _ l p mk, h, ρ => by
      simp only [compUnInl, dynX, exprWork_exprUnInl W l h.1 ρ, exprUnInl_eval' l h.1 ρ]
      congr 1; unfold loopX; congr 1; apply List.map_congr_left
      intro x _; simp [dynX_compUnInl A W p h.2.1 (.cons x ρ), exprWork_exprUnInl W mk h.2.2]
  | _, _, .foldM _ l z f, h, ρ => by
      have hf : (fun x acc => wireEval (compUnInl f h.2.2) (.cons x (.cons acc ρ))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc => wireEval_compUnInl' f h.2.2 (.cons x (.cons acc ρ))
      simp only [compUnInl, dynX, exprWork_exprUnInl W l h.1 ρ, exprWork_exprUnInl W z h.2.1 ρ,
        exprUnInl_eval' l h.1 ρ, exprUnInl_eval' z h.2.1 ρ, hf]
      congr 3; ext v; simp only [Set.mem_ofPred_eq, dynX_compUnInl A W f h.2.2]

@[expose] def inlWireImpl {ι : Type} {T : OracleSpec ι} (I : Iface S₀ T) (R : RestQ S₀ T) :
    QueryImpl (unifSpec + wireSpec I) (OracleComp (unifSpec + wireSpec (Iface.addRest I R)))
  | .inl u => (query (spec := unifSpec + wireSpec (Iface.addRest I R)) (.inl u) :
      OracleComp (unifSpec + wireSpec (Iface.addRest I R)) (unifSpec.Range u))
  | .inr ⟨g, x⟩ => (query (spec := unifSpec + wireSpec (Iface.addRest I R)) (.inr ⟨.inl g, x⟩) :
      OracleComp (unifSpec + wireSpec (Iface.addRest I R)) (I.cod g).denote)

theorem wireEval_inlR {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    (I : Iface S₀ T) (R : RestQ S₀ T) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      wireEval (Comp.inlR I R cm) ρ = simulateQ (inlWireImpl I R) (wireEval cm ρ)
  | _, _, .ret _, _ => by simp [Comp.inlR, wireEval]
  | _, _, .bind c k, ρ => by
      simp only [Comp.inlR, wireEval, wireEval_inlR I R c ρ, simulateQ_bind]
      exact bind_congr fun x => wireEval_inlR I R k (.cons x ρ)
  | _, _, .ite _ c d, ρ => by
      simp only [Comp.inlR, wireEval]; split <;> simp [wireEval_inlR I R c ρ, wireEval_inlR I R d ρ]
  | _, _, .caseOpt e n s, ρ => by
      simp only [Comp.inlR, wireEval]
      cases e.eval ρ <;> simp [wireEval_inlR I R n ρ, wireEval_inlR I R s]
  | _, _, .caseSum e l r, ρ => by
      simp only [Comp.inlR, wireEval]
      cases e.eval ρ <;> simp [wireEval_inlR I R l, wireEval_inlR I R r]
  | _, _, .sample _ _, _ => by
      dsimp only [Comp.inlR, wireEval]; rw [← QueryImpl.simulateQ_compose]; congr 1
  | _, _, .query g e, ρ => by
      simp only [Comp.inlR, wireEval]
      exact (simulateQ_HasQuery_query (impl := inlWireImpl I R) (Sum.inr ⟨g, e.eval ρ⟩)).symm
  | _, _, .iter _ _ body, ρ => by
      dsimp only [Comp.inlR, wireEval]; rw [simulateQ_iterM]
      congr 1; funext a; exact wireEval_inlR I R body (.cons a ρ)
  | _, _, .findM _ _ p, ρ => by
      dsimp only [Comp.inlR, wireEval]; rw [simulateQ_findML]
      congr 1; funext x; exact wireEval_inlR I R p (.cons x ρ)
  | _, _, .anyM _ _ p, ρ => by
      dsimp only [Comp.inlR, wireEval]; rw [simulateQ_anyML]
      congr 1; funext x; exact wireEval_inlR I R p (.cons x ρ)
  | _, _, .mapM _ _ f, ρ => by
      dsimp only [Comp.inlR, wireEval]; rw [simulateQ_mapML]
      congr 1; funext x; exact wireEval_inlR I R f (.cons x ρ)
  | _, _, .consumeFirstM _ _ p _, ρ => by
      dsimp only [Comp.inlR, wireEval]; rw [simulateQ_consumeFirstML]
      congr 1; funext x; exact wireEval_inlR I R p (.cons x ρ)
  | _, _, .foldM _ _ _ f, ρ => by
      dsimp only [Comp.inlR, wireEval]; rw [simulateQ_foldML]
      congr 1; funext x acc; exact wireEval_inlR I R f (.cons x (.cons acc ρ))

private theorem mem_gsupp_inl_bind_iff {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface S₀ T) (A₀ : AnsPred I₀) {α : Type} (u : unifSpec.Domain)
    (f : unifSpec.Range u → OracleComp (unifSpec + wireSpec I₀) α) (z : α) :
    z ∈ gsupp I₀ A₀ (query (spec := unifSpec + wireSpec I₀) (.inl u) >>= f) ↔
      ∃ c, z ∈ gsupp I₀ A₀ (f c) := by
  refine ⟨fun hz => let ⟨c, _, hz'⟩ := mem_gsupp_bind hz; ⟨c, hz'⟩, fun ⟨c, hz⟩ => ?_⟩
  refine mem_gsupp_bind_of A₀ ?_ hz
  show some c ∈ support (simulateQ (ansGuard I₀ A₀)
    (query (spec := unifSpec + wireSpec I₀) (.inl u))).run
  rw [simulateQ_HasQuery_query]; simp only [ansGuard, OptionT.run_lift, mem_support_bind_iff]
  exact ⟨c, mem_support_query _ _, by simp⟩

private theorem mem_gsupp_inr_bind_iff {ι : Type} {T : OracleSpec ι}
    (I₀ : Iface S₀ T) (A₀ : AnsPred I₀) {α : Type} (g : I₀.Tag) (x : (I₀.dom g).denote)
    (f : (I₀.cod g).denote → OracleComp (unifSpec + wireSpec I₀) α) (z : α) :
    z ∈ gsupp I₀ A₀ (query (spec := unifSpec + wireSpec I₀) (.inr ⟨g, x⟩) >>= f) ↔
      ∃ y, A₀ g x y ∧ z ∈ gsupp I₀ A₀ (f y) := by
  classical
  refine ⟨fun hz => let ⟨y, hy, hz'⟩ := mem_gsupp_bind hz;
    ⟨y, gsupp_query_inr_subset A₀ g x hy, hz'⟩, fun ⟨y, hA, hz⟩ => ?_⟩
  refine mem_gsupp_bind_of A₀ ?_ hz
  show (some y : Option ((unifSpec + wireSpec I₀).Range (.inr ⟨g, x⟩))) ∈
    support (simulateQ (ansGuard I₀ A₀) (query (spec := unifSpec + wireSpec I₀) (.inr ⟨g, x⟩))).run
  rw [simulateQ_HasQuery_query]
  simp only [ansGuard, OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc, pure_bind,
    Option.elim_some, mem_support_bind_iff]
  exact ⟨y, mem_support_query _ _, by rw [ite_eq_left hA]; change _ ∈ support (pure _); simp⟩

theorem gsupp_simulateQ_inlWireImpl {ι : Type} {T : OracleSpec ι}
    (I : Iface S₀ T) (R : RestQ S₀ T) (A : AnsPred (Iface.addRest I R)) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α),
      gsupp (Iface.addRest I R) A (simulateQ (inlWireImpl I R) oa) =
        gsupp I (fun g x y => A (.inl g) x y) oa := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure _ => ext; simp [gsupp]
  | query_bind t mx ih =>
      ext z; rw [simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq]
      rcases t with u | ⟨g, x⟩
      · exact (mem_gsupp_inl_bind_iff (Iface.addRest I R) A u _ z).trans
          ((exists_congr fun c => by rw [ih c]).trans
            (mem_gsupp_inl_bind_iff I (fun g x y => A (.inl g) x y) u mx z).symm)
      · exact (mem_gsupp_inr_bind_iff (Iface.addRest I R) A (.inl g) x _ z).trans
          ((exists_congr fun y => and_congr_right fun _ => by rw [ih y]).trans
            (mem_gsupp_inr_bind_iff I (fun g x y => A (.inl g) x y) g x mx z).symm)

theorem gsupp_inlR_eq {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    (I : Iface S₀ T) (R : RestQ S₀ T) (A : AnsPred (Iface.addRest I R))
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) :
    gsupp (Iface.addRest I R) A (wireEval (Comp.inlR I R cm) ρ) =
      gsupp I (fun g x y => A (.inl g) x y) (wireEval cm ρ) := by
  rw [wireEval_inlR, gsupp_simulateQ_inlWireImpl]

@[expose] def siteDInlR {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    (I : Iface S₀ T) (R : RestQ S₀ T) (W : SiteD O (Iface.addRest I R)) : SiteD O I where
  f := W.f
  s := W.s
  q g x := W.q (.inl g) x

theorem dynX_inlR {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    (I : Iface S₀ T) (R : RestQ S₀ T) (A : AnsPred (Iface.addRest I R))
    (W : SiteD O (Iface.addRest I R)) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      dynX A W (Comp.inlR I R cm) ρ =
        dynX (fun g x y => A (.inl g) x y) (siteDInlR I R W) cm ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => rfl
  | _, _, .bind c k, ρ => by
      simp only [Comp.inlR, dynX, dynX_inlR I R A W c ρ, gsupp_inlR_eq I R A c ρ]
      congr 3; funext x; exact dynX_inlR I R A W k (.cons x ρ)
  | _, _, .ite _ c d, ρ => by
      dsimp only [Comp.inlR, dynX]; rw [dynX_inlR I R A W c ρ, dynX_inlR I R A W d ρ]; rfl
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [Comp.inlR, dynX]
      cases e.eval ρ <;> simp only [dynX_inlR I R A W n ρ, dynX_inlR I R A W s] <;> rfl
  | _, _, .caseSum e l r, ρ => by
      dsimp only [Comp.inlR, dynX]
      cases e.eval ρ <;> simp only [dynX_inlR I R A W l, dynX_inlR I R A W r] <;> rfl
  | _, _, .iter _ e body, ρ => by
      have hb : (fun a => wireEval (Comp.inlR I R body) (.cons a ρ)) =
          (fun a => simulateQ (inlWireImpl I R) (wireEval body (.cons a ρ))) :=
        funext fun a => wireEval_inlR I R body (.cons a ρ)
      dsimp only [Comp.inlR, dynX]; rw [hb]; change exprWork (siteDInlR I R W).f e ρ + _ = _
      congr 3; ext v
      simp only [Set.mem_ofPred_eq, ← simulateQ_iterM, gsupp_simulateQ_inlWireImpl,
        dynX_inlR I R A W body]
  | _, _, .findM _ l p, ρ | _, _, .anyM _ l p, ρ | _, _, .mapM _ l p, ρ => by
      dsimp only [Comp.inlR, dynX]; change exprWork (siteDInlR I R W).f l ρ + _ = _
      congr 1; unfold loopX; congr 1
      exact List.map_congr_left fun x _ => dynX_inlR I R A W p (.cons x ρ)
  | _, _, .consumeFirstM _ l p _, ρ => by
      dsimp only [Comp.inlR, dynX]; change exprWork (siteDInlR I R W).f l ρ + _ = _
      congr 1; unfold loopX; congr 1; apply List.map_congr_left
      intro x _; rw [dynX_inlR I R A W p (.cons x ρ)]; rfl
  | _, _, .foldM _ l z f, ρ => by
      have hf : (fun x acc => wireEval (Comp.inlR I R f) (.cons x (.cons acc ρ))) =
          (fun x acc => simulateQ (inlWireImpl I R) (wireEval f (.cons x (.cons acc ρ)))) :=
        funext fun x => funext fun acc => wireEval_inlR I R f (.cons x (.cons acc ρ))
      dsimp only [Comp.inlR, dynX]; rw [hf]
      change exprWork (siteDInlR I R W).f l ρ + exprWork (siteDInlR I R W).f z ρ + _ = _
      congr 3; ext v
      simp only [Set.mem_ofPred_eq, ← simulateQ_foldML, gsupp_simulateQ_inlWireImpl,
        dynX_inlR I R A W f]

/-- No `.op` calls in an expression (`exprWork f e ρ = 0` identically for every `f` and `ρ`). -/
@[expose] def OpFreeExpr {O : Ops S₀} : {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => OpFreeExpr a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b
  | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b =>
      OpFreeExpr a && OpFreeExpr b
  | _, _, .ite c a b | _, _, .tset c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b
  | _, _, .foldrB _ c a b => OpFreeExpr c && OpFreeExpr a && OpFreeExpr b

theorem exprWork_eq_zero_of_opFree {O : Ops S₀} (f : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
      OpFreeExpr e = true → exprWork f e ρ = 0
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => rfl
  | _, _, .op _ _, _, h => Bool.noConfusion h
  | _, _, .mulK _ a, ρ, h | _, _, .divK _ a, ρ, h | _, _, .modK _ a, ρ, h | _, _, .not a, ρ, h
  | _, _, .fst a, ρ, h | _, _, .snd a, ρ, h | _, _, .inl a, ρ, h | _, _, .inr a, ρ, h
  | _, _, .some a, ρ, h | _, _, .len a, ρ, h | _, _, .tconst a, ρ, h =>
      exprWork_eq_zero_of_opFree f a ρ h
  | _, _, .add a b, ρ, h | _, _, .sub a b, ρ, h | _, _, .lt a b, ρ, h | _, _, .eqN a b, ρ, h
  | _, _, .and a b, ρ, h | _, _, .pair a b, ρ, h | _, _, .cons a b, ρ, h | _, _, .take a b, ρ, h
  | _, _, .appendL _ a b, ρ, h | _, _, .tget a b, ρ, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      simp [exprWork, exprWork_eq_zero_of_opFree f a ρ ha, exprWork_eq_zero_of_opFree f b ρ hb]
  | _, _, .letE a b, ρ, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      simp [exprWork, exprWork_eq_zero_of_opFree f a ρ ha,
        exprWork_eq_zero_of_opFree f b (.cons (a.eval ρ) ρ) hb]
  | _, _, .ite c a b, ρ, h | _, _, .tset c a b, ρ, h => by
      obtain ⟨⟨hc, ha⟩, hb⟩ := (Bool.and_eq_true_iff.1 h).imp_left Bool.and_eq_true_iff.1
      simp [exprWork, exprWork_eq_zero_of_opFree f c ρ hc, exprWork_eq_zero_of_opFree f a ρ ha,
        exprWork_eq_zero_of_opFree f b ρ hb]
  | _, _, .caseOpt c a b, ρ, h => by
      obtain ⟨⟨hc, ha⟩, hb⟩ := (Bool.and_eq_true_iff.1 h).imp_left Bool.and_eq_true_iff.1
      simp only [exprWork, exprWork_eq_zero_of_opFree f c ρ hc, Nat.zero_add]
      cases c.eval ρ with
      | none => exact exprWork_eq_zero_of_opFree f a ρ ha
      | some v => exact exprWork_eq_zero_of_opFree f b (.cons v ρ) hb
  | _, _, .caseSum c a b, ρ, h => by
      obtain ⟨⟨hc, ha⟩, hb⟩ := (Bool.and_eq_true_iff.1 h).imp_left Bool.and_eq_true_iff.1
      simp only [exprWork, exprWork_eq_zero_of_opFree f c ρ hc, Nat.zero_add]
      cases c.eval ρ with
      | inl v => exact exprWork_eq_zero_of_opFree f a (.cons v ρ) ha
      | inr v => exact exprWork_eq_zero_of_opFree f b (.cons v ρ) hb
  | _, _, .findB _ a b, ρ, h | _, _, .anyB _ a b, ρ, h | _, _, .mapB _ a b, ρ, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      simp only [exprWork, exprWork_eq_zero_of_opFree f a ρ ha, Nat.zero_add]
      unfold Computational.Proofs.ReductionDsl.CostAlg.Work.loopX
      exact List.sum_eq_zero fun y hy => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.1 hy; exact exprWork_eq_zero_of_opFree f b (.cons x ρ) hb
  | _, _, .foldrB _ c a b, ρ, h => by
      obtain ⟨⟨hc, ha⟩, hb⟩ := (Bool.and_eq_true_iff.1 h).imp_left Bool.and_eq_true_iff.1
      simp only [exprWork, exprWork_eq_zero_of_opFree f c ρ hc, exprWork_eq_zero_of_opFree f a ρ ha,
        Nat.zero_add]
      rw [foldrX_congr_local (fun _ _ => rfl) (fun x acc => exprWork_eq_zero_of_opFree f b _ hb)]
      exact foldrX_zero _ _ _

theorem qFree_of_opFree {O : Ops S₀} {ι : Type} {T : OracleSpec ι} (tbl : OpQTbl O T) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t), OpFreeExpr e = true → qFree tbl e = true := by
  intro _ _ e; induction e with
  | op _ _ => intro h; exact Bool.noConfusion h
  | _ => intro h; simp_all [OpFreeExpr, qFree]

theorem liftE_of_qFree {O : Ops S₀} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (h : qFree tbl e = true) :
    liftE I E tbl stbl e = .ret e := by
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ =>
      have ho : (tbl o).isSome = false := by
        have h1 := (Bool.and_eq_true_iff.1 h).1; cases ht : (tbl o).isSome <;> simp [ht] at h1 ⊢
      dsimp only [liftE]; rw [dite_eq_right (by simp [ho])]; dsimp only [guardQ]; rw [ite_eq_left h]
  | _ => dsimp only [liftE, guardQ]; rw [ite_eq_left h]

theorem exprWork_renameM {O : Ops S₀} (opX : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ Δ : List (Ty S₀)} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S₀}
      (e : Expr O Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      exprWork opX (Expr.renameM ξ e) ρ₂ = exprWork opX e ρ₁ := by
  intro _ Δ ξ _ e; induction e generalizing Δ <;> intro ρ₁ ρ₂ hξ
  case var | unit | bool | nat | none | nil => rfl
  case op o a ih => simp only [Expr.renameM, exprWork, Expr.renameM_eval a hξ, ih hξ]
  case mulK ih | divK ih | modK ih | not ih | fst ih | snd ih | inl ih | inr ih | some ih
    | len ih | tconst ih => simp only [Expr.renameM, exprWork, ih hξ]
  case add ih1 ih2 | sub ih1 ih2 | lt ih1 ih2 | eqN ih1 ih2 | and ih1 ih2 | pair ih1 ih2
    | cons ih1 ih2 | take ih1 ih2 | appendL ih1 ih2 | tget ih1 ih2 =>
      simp only [Expr.renameM, exprWork, ih1 hξ, ih2 hξ]
  case ite ih1 ih2 ih3 | tset ih1 ih2 ih3 =>
      simp only [Expr.renameM, exprWork, ih1 hξ, ih2 hξ, ih3 hξ]
  case letE e _ ihe ihb =>
      simp only [Expr.renameM, exprWork, Expr.renameM_eval e hξ, ihe hξ,
        ihb (get_liftRen hξ (e.eval ρ₁))]
  case caseOpt e _ _ ihe ihn ihs =>
      simp only [Expr.renameM, exprWork, Expr.renameM_eval e hξ, ihe hξ]
      cases e.eval ρ₁ with
      | none => simp only [Option.elim, ihn hξ]
      | some v => simp only [Option.elim, ihs (get_liftRen hξ v)]
  case caseSum e _ _ ihe ihl ihr =>
      simp only [Expr.renameM, exprWork, Expr.renameM_eval e hξ, ihe hξ]
      cases e.eval ρ₁ with
      | inl x => simp only [Sum.elim_inl, ihl (get_liftRen hξ x)]
      | inr y => simp only [Sum.elim_inr, ihr (get_liftRen hξ y)]
  case findB l _ ihl ihp | anyB l _ ihl ihp | mapB l _ ihl ihp =>
      simp only [Expr.renameM, exprWork, Expr.renameM_eval l hξ, ihl hξ]
      exact congrArg (exprWork opX l ρ₁ + ·)
        (congrArg (Computational.Proofs.ReductionDsl.CostAlg.Work.loopX _ (l.eval ρ₁))
          (funext fun x => ihp (get_liftRen hξ x)))
  case foldrB l z f ihl ihz ihf =>
      simp only [Expr.renameM, exprWork, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ,
        ihl hξ, ihz hξ]
      exact congrArg _ (foldrX_congr_local
        (fun x a => Expr.renameM_eval f (get_liftRen (get_liftRen hξ a) x))
        (fun x a => ihf (get_liftRen (get_liftRen hξ a) x)) _ _)

private theorem iterM_congr_loc {m : Type → Type} [Monad m] {α : Type}
    {f g : α → m α} (h : ∀ a, f a = g a) : ∀ n a, iterM f n a = iterM g n a
  | 0, _ => rfl
  | n + 1, a => by simp only [iterM, h a]; exact bind_congr fun b => iterM_congr_loc h n b

private theorem foldML_congr_loc {m : Type → Type} [Monad m] {α β : Type}
    {f g : α → β → m β} (h : ∀ x b, f x b = g x b) : ∀ b xs, foldML f b xs = foldML g b xs
  | _, [] => rfl
  | b, x :: xs => by simp only [foldML, h x b]; exact bind_congr fun b' => foldML_congr_loc h b' xs

theorem wireEval_renameM {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} :
    ∀ {Γ Δ : List (Ty S₀)} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S₀}
      (c : Comp O I Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      wireEval (Comp.renameM ξ c) ρ₂ = wireEval c ρ₁ := by
  intro _ Δ ξ _ c; induction c generalizing Δ <;> intro ρ₁ ρ₂ hξ
  case ret e | sample e => simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
  case query e => simp only [Comp.renameM, wireEval]; rw [Expr.renameM_eval e hξ]
  case bind c _ ihc ihk =>
      simp only [Comp.renameM, wireEval, ihc hξ]; exact bind_congr fun x => ihk (get_liftRen hξ x)
  case ite b _ _ ihc ihd =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval b hξ]
      split_ifs <;> [exact ihc hξ; exact ihd hξ]
  case caseOpt e _ _ ihn ihs =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
      cases e.eval ρ₁ with | none => exact ihn hξ | some x => exact ihs (get_liftRen hξ x)
  case caseSum e _ _ ihl ihr =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
      cases e.eval ρ₁ with | inl x => exact ihl (get_liftRen hξ x) | inr y => exact ihr (get_liftRen hξ y)
  case iter e _ ihb =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
      exact iterM_congr_loc (fun a => ihb (get_liftRen hξ a)) _ _
  case findM l _ ih | anyM l _ ih | mapM l _ ih =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ]
      congr 1; funext x; exact ih (get_liftRen hξ x)
  case consumeFirstM l _ mk ihp =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ]; congr 1
      · funext x; exact ihp (get_liftRen hξ x)
      · funext x; exact Expr.renameM_eval mk (get_liftRen hξ x)
  case foldM l z _ ihf =>
      simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ]
      exact foldML_congr_loc (fun x a => ihf (get_liftRen (get_liftRen hξ a) x)) _ _

theorem dynX_renameM {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) (W : SiteD O I) :
    ∀ {Γ Δ : List (Ty S₀)} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S₀}
      (c : Comp O I Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      dynX A W (Comp.renameM ξ c) ρ₂ = dynX A W c ρ₁ := by
  intro _ Δ ξ _ c; induction c generalizing Δ <;> intro ρ₁ ρ₂ hξ
  case ret e => exact exprWork_renameM W.f e hξ
  case sample e | query e =>
      simp only [Comp.renameM, dynX, exprWork_renameM W.f e hξ, Expr.renameM_eval e hξ]
  case bind c _ ihc ihk =>
      simp only [Comp.renameM, dynX, ihc hξ, wireEval_renameM c hξ]
      congr 2; ext v; simp only [Set.mem_image]
      exact exists_congr fun x => and_congr_right fun _ => by rw [ihk (get_liftRen hξ x)]
  case ite b _ _ ihc ihd =>
      simp only [Comp.renameM, dynX, exprWork_renameM W.f b hξ, Expr.renameM_eval b hξ]
      split_ifs <;> [exact congrArg _ (ihc hξ); exact congrArg _ (ihd hξ)]
  case caseOpt e _ _ ihn ihs =>
      simp only [Comp.renameM, dynX, exprWork_renameM W.f e hξ, Expr.renameM_eval e hξ]
      cases e.eval ρ₁ with
      | none => simp only [Option.elim, ihn hξ]
      | some x => simp only [Option.elim, ihs (get_liftRen hξ x)]
  case caseSum e _ _ ihl ihr =>
      simp only [Comp.renameM, dynX, exprWork_renameM W.f e hξ, Expr.renameM_eval e hξ]
      cases e.eval ρ₁ with
      | inl x => simp only [Sum.elim_inl, ihl (get_liftRen hξ x)]
      | inr y => simp only [Sum.elim_inr, ihr (get_liftRen hξ y)]
  case iter e body ihb =>
      have hiter : ∀ k, iterM (fun a => wireEval (Comp.renameM (liftRen ξ) body) (.cons a ρ₂))
          k ((Expr.renameM ξ e).eval ρ₂) = iterM (fun a => wireEval body (.cons a ρ₁)) k (e.eval ρ₁) :=
        fun k => by rw [Expr.renameM_eval e hξ]; exact iterM_congr_loc (fun a => wireEval_renameM body (get_liftRen hξ a)) k _
      simp only [Comp.renameM, dynX, exprWork_renameM W.f e hξ, hiter]; congr 3; ext v
      exact exists_congr fun k => and_congr_right fun _ =>
        exists_congr fun a => and_congr_right fun _ => by rw [ihb (get_liftRen hξ a)]
  case findM l _ ih | anyM l _ ih | mapM l _ ih =>
      simp only [Comp.renameM, dynX, exprWork_renameM W.f l hξ, Expr.renameM_eval l hξ]
      exact congrArg (exprWork W.f l ρ₁ + ·) (congrArg (loopX _ (l.eval ρ₁)) (funext fun x => ih (get_liftRen hξ x)))
  case consumeFirstM l _ mk ih =>
      simp only [Comp.renameM, dynX, exprWork_renameM W.f l hξ, Expr.renameM_eval l hξ]
      exact congrArg (exprWork W.f l ρ₁ + ·) (congrArg (loopX _ (l.eval ρ₁)) (funext fun x => by
        rw [ih (get_liftRen hξ x), exprWork_renameM W.f mk (get_liftRen hξ x)]))
  case foldM l z f ihf =>
      have hfold : ∀ k, foldML (fun x a => wireEval (Comp.renameM (liftRen (liftRen ξ)) f)
          (.cons x (.cons a ρ₂))) (z.eval ρ₁) ((l.eval ρ₁).take k) =
          foldML (fun x a => wireEval f (.cons x (.cons a ρ₁))) (z.eval ρ₁) ((l.eval ρ₁).take k) :=
        fun k => foldML_congr_loc (fun x a => wireEval_renameM f (get_liftRen (get_liftRen hξ a) x)) _ _
      simp only [Comp.renameM, dynX, exprWork_renameM W.f l hξ, exprWork_renameM W.f z hξ,
        Expr.renameM_eval l hξ, Expr.renameM_eval z hξ, hfold]; congr 3; ext v
      exact exists_congr fun k => and_congr_right fun _ => exists_congr fun x =>
        and_congr_right fun _ => exists_congr fun a => and_congr_right fun _ => by
          rw [ihf (get_liftRen (get_liftRen hξ a) x)]

section WkAndGsupp
variable {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} {A : AnsPred I}
  {Γ : List (Ty S₀)}

theorem wireEval_wk1 {a t : Ty S₀} (c : Comp O I Γ t) (x : a.denote) (ρ : Env Γ) :
    wireEval (c.wk1 (a := a)) (.cons x ρ) = wireEval c ρ := wireEval_renameM c (fun _ _ => rfl)

theorem wireEval_wk2 {a b t : Ty S₀} (c : Comp O I Γ t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    wireEval (c.wk2 (a := a) (b := b)) (.cons x (.cons y ρ)) = wireEval c ρ :=
  wireEval_renameM c (fun _ _ => rfl)

theorem dynX_wk1 (A : AnsPred I) (W : SiteD O I) {a t : Ty S₀}
    (c : Comp O I Γ t) (x : a.denote) (ρ : Env Γ) :
    dynX A W (c.wk1 (a := a)) (.cons x ρ) = dynX A W c ρ := dynX_renameM A W c (fun _ _ => rfl)

theorem dynX_wk2 (A : AnsPred I) (W : SiteD O I) {a b t : Ty S₀}
    (c : Comp O I Γ t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    dynX A W (c.wk2 (a := a) (b := b)) (.cons x (.cons y ρ)) = dynX A W c ρ :=
  dynX_renameM A W c (fun _ _ => rfl)

theorem mem_gsupp_of_comp_eq {t : Ty S₀} {c₁ c₂ : Comp O I Γ t} (hc : c₁ = c₂)
    {ρ : Env Γ} {y : t.denote} (hy : y ∈ gsupp I A (wireEval c₁ ρ)) :
    y ∈ gsupp I A (wireEval c₂ ρ) := hc ▸ hy

theorem mem_gsupp_wk1 {a t : Ty S₀} {c : Comp O I Γ t} {x : a.denote} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (Comp.wk1 (a := a) c) (.cons x ρ))) :
    y ∈ gsupp I A (wireEval c ρ) := by rwa [wireEval_wk1] at hy

theorem mem_gsupp_ite_false {t : Ty S₀} {c d : Comp O I Γ t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.ite (.var .zero) c.wk1 d.wk1) (.cons (false : Ty.bool.denote) ρ))) :
    y ∈ gsupp I A (wireEval d ρ) := mem_gsupp_wk1 (a := .bool) hy

theorem mem_gsupp_ite_true {t : Ty S₀} {c d : Comp O I Γ t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.ite (.var .zero) c.wk1 d.wk1) (.cons (true : Ty.bool.denote) ρ))) :
    y ∈ gsupp I A (wireEval c ρ) := mem_gsupp_wk1 (a := .bool) hy

theorem mem_gsupp_caseOpt_none {a t : Ty S₀} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.caseOpt (.var .zero) n.wk1 (s.renameM (liftRen (fun ⦃_⦄ v => .succ v))))
      (.cons (none : (Ty.opt a).denote) ρ))) :
    y ∈ gsupp I A (wireEval n ρ) := mem_gsupp_wk1 (a := .opt a) hy

theorem mem_gsupp_caseOpt_some {a t : Ty S₀} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {x : a.denote} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ gsupp I A (wireEval (.caseOpt (.var .zero) n.wk1 (s.renameM (liftRen (fun ⦃_⦄ v => .succ v))))
      (.cons (some x : (Ty.opt a).denote) ρ))) :
    y ∈ gsupp I A (wireEval s (.cons x ρ)) := by
  have h : wireEval (s.renameM (liftRen (fun ⦃_⦄ (v : Var Γ _) => Var.succ (u := .opt a) v)))
      (.cons x (.cons (some x : (Ty.opt a).denote) ρ)) = wireEval s (.cons x ρ) :=
    wireEval_renameM s (fun _ v => by cases v <;> rfl)
  rw [← h]; exact hy

end WkAndGsupp

theorem env_get_zero {Γ : List (Ty S₀)} {τ : Ty S₀} (x : τ.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get .zero = x := rfl

theorem env_get_succ {Γ : List (Ty S₀)} {σ τ : Ty S₀} (x : σ.denote) (ρ : Env Γ) (v : Var Γ τ) :
    (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

theorem castExpr_eq_self {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀} (h : t = t) (e : Expr O Γ t) :
    castExpr h e = e := rfl

theorem qFree_castExpr {O₀ : Ops S₀} {ι : Type} {T' : OracleSpec ι} (tbl : OpQTbl O₀ T')
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (e : Expr O₀ Γ t₁) :
    qFree tbl (castExpr h e) = qFree tbl e := by cases h; rfl

theorem qFree_renExpr {O₀ : Ops S₀} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O₀ T')
    {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O₀ Γ₁ t) :
    qFree tbl (renExpr f e) = qFree tbl e := by
  induction e generalizing Γ₂ <;> simp [renExpr, qFree, *]

theorem ite_inv {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} {v : t.denote}
    (h : (Expr.ite c a b).eval ρ = v) : a.eval ρ = v ∨ b.eval ρ = v := by
  dsimp only [Expr.eval] at h; cases hc : c.eval ρ <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  · exact Or.inr h
  · exact Or.inl h

theorem caseOpt_inv {O : Ops S₀} {Γ : List (Ty S₀)} {t u : Ty S₀}
    {o : Expr O Γ (.opt t)} {n : Expr O Γ u} {sE : Expr O (t :: Γ) u} {ρ : Env Γ} {v : u.denote}
    (h : (Expr.caseOpt o n sE).eval ρ = v) :
    n.eval ρ = v ∨ ∃ y, o.eval ρ = some y ∧ sE.eval (.cons y ρ) = v := by
  cases ho : o.eval ρ with
  | none => exact Or.inl (by simpa only [Expr.eval, ho] using h)
  | some y => exact Or.inr ⟨y, rfl, by simpa only [Expr.eval, ho] using h⟩

end CoreBase

theorem foldr_set_len_aux {α : Type} (idx total : ℕ) (val : α) :
    ∀ (xs : List α), (xs.foldr (fun x (acc : ℕ × List α) =>
      (acc.1 + 1, (if decide (idx + (acc.1 + 1) = total) then val else x) :: acc.2)) (0, [])).2.length = xs.length
  | [] => rfl
  | _ :: xs => by simp only [List.foldr_cons, List.length_cons, foldr_set_len_aux idx total val xs]

theorem foldr_set_mem_aux {α : Type} (idx total : ℕ) (val : α) :
    ∀ (xs : List α) {y : α}, y ∈ (xs.foldr (fun x (acc : ℕ × List α) =>
      (acc.1 + 1, (if decide (idx + (acc.1 + 1) = total) then val else x) :: acc.2)) (0, [])).2 →
      y = val ∨ y ∈ xs
  | [], _, h => nomatch h
  | x :: xs, y, h => by
      simp only [List.foldr_cons, List.mem_cons] at h
      rcases h with h | h
      · by_cases hp : decide (idx + ((xs.foldr (fun x (acc : ℕ × List α) =>
            (acc.1 + 1, (if decide (idx + (acc.1 + 1) = total) then val else x) :: acc.2)) (0, [])).1 + 1) = total) = true
        · simp only [hp, ↓reduceIte] at h; exact Or.inl h
        · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h; subst h; exact Or.inr List.mem_cons_self
      · rcases foldr_set_mem_aux idx total val xs h with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem x hmem)

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
