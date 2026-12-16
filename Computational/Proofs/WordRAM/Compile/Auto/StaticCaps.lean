/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`CompOps`, `ExprOps` in statements)
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
-- proof-setup: allow-public-import (`reSampC` in statements)
public import Computational.Proofs.WordRAM.Compile.ReSamp
-- proof-setup: allow-public-import (`liftC`, `qFree` in statements)
public import Computational.Proofs.ReductionDsl.OpQuery
-- proof-setup: allow-public-import (`Comp.inlR`, `RestQ` in statements)
public import Computational.Proofs.ReductionDsl.OpQueryRest
-- proof-setup: allow-public-import (`advQuerySitesAux`, `advHaltSitesAux` in statements)
public import Computational.Proofs.WordRAM.Link.TransducerLink2
-- proof-setup: allow-public-import (`compFitsW` in statements)
public import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import ProofLib.Solvers
meta import ProofLib.Solvers

/-! # Generic Static Caps, Structural Preservation & Advice-Site Bounds (`Auto/StaticCaps`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Auto.StaticCaps

open OracleSpec
open _root_.MainSecurity (RAMProgram)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl RestQ SampQTbl TEmbed guardQ liftC liftE qFree)
open Interface (AnsPred EnvFitsW ValFitsW gsupp wireEval)
open Fits (exprFitsW_val)
open Spec (compFitsW)
open GsuppFits (gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open CodeSizeDepth (CompOps ExprOps)
open ReSamp (reSampC)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)

section Structural
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def SimpleComp : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret _ | _, _, .query _ _ => True
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => SimpleComp c ∧ SimpleComp k
  | _, _, .sample _ _ | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => False

@[expose] def NoSamples : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret _ | _, _, .query _ _ => True
  | _, _, .sample _ _ => False
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => NoSamples c ∧ NoSamples k
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body
  | _, _, .mapM _ _ body | _, _, .consumeFirstM _ _ body _ | _, _, .foldM _ _ _ body => NoSamples body

theorem compFitsW_gsupp_valFitsW_simple {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), SimpleComp c → ∀ (ρ : Env Γ),
      EnvFitsW w enc ρ → compFitsW w enc A c ρ → ∀ y ∈ gsupp I A (wireEval c ρ), ValFitsW w enc t y
  | _, _, .ret e, _, ρ, hρ, hF, _, hy => mem_gsupp_pure hy ▸ exprFitsW_val w enc e ρ hρ hF
  | _, _, .query g e, _, ρ, _, hF, y, hy => hF.2 y (gsupp_query_inr_subset A g (e.eval ρ) hy)
  | _, _, .bind _ k, hc, ρ, hρ, hF, y, hy =>
      let ⟨x, hx, hyk⟩ := mem_gsupp_bind hy; let ⟨hxV, hkF⟩ := hF.2 x hx
      compFitsW_gsupp_valFitsW_simple k hc.2 (.cons x ρ) ⟨hxV, hρ⟩ hkF y hyk
  | _, _, .ite _ c d, hc, ρ, hρ, hF, y, hy => by
      dsimp only [wireEval] at hy; dsimp only [compFitsW] at hF
      split at hy
      · next h => rw [ite_eq_left h] at hF; exact compFitsW_gsupp_valFitsW_simple c hc.1 ρ hρ hF.2 y hy
      · next h => rw [ite_eq_right h] at hF; exact compFitsW_gsupp_valFitsW_simple d hc.2 ρ hρ hF.2 y hy
  | _, _, .caseOpt e n s, hc, ρ, hρ, hF, y, hy => by
      have heV := exprFitsW_val w enc e ρ hρ hF.1; have h2 := hF.2; dsimp only [wireEval] at hy
      rcases he : e.eval ρ with _ | x <;> rw [he] at h2 hy
      · exact compFitsW_gsupp_valFitsW_simple n hc.1 ρ hρ h2 y hy
      · rw [he] at heV; exact compFitsW_gsupp_valFitsW_simple s hc.2 (.cons x ρ) ⟨heV, hρ⟩ h2 y hy
  | _, _, .caseSum e l r, hc, ρ, hρ, hF, y, hy => by
      have heV := exprFitsW_val w enc e ρ hρ hF.1; have h2 := hF.2; dsimp only [wireEval] at hy
      rcases he : e.eval ρ with x | x <;> rw [he] at heV h2 hy
      · exact compFitsW_gsupp_valFitsW_simple l hc.1 (.cons x ρ) ⟨heV, hρ⟩ h2 y hy
      · exact compFitsW_gsupp_valFitsW_simple r hc.2 (.cons x ρ) ⟨heV, hρ⟩ h2 y hy
  | _, _, .sample _ _, hc, _, _, _, _, _ | _, _, .iter _ _ _, hc, _, _, _, _, _
  | _, _, .findM _ _ _, hc, _, _, _, _, _ | _, _, .anyM _ _ _, hc, _, _, _, _, _
  | _, _, .mapM _ _ _, hc, _, _, _, _, _ | _, _, .consumeFirstM _ _ _ _, hc, _, _, _, _, _
  | _, _, .foldM _ _ _ _, hc, _, _, _, _, _ => nomatch hc

theorem reSampC_simple_queries {f : (s : I.smp.Samp) → (I.smp.sDom s).denote → OracleComp unifSpec (I.smp.sTy s).denote} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), SimpleComp c →
      SimpleComp (reSampC (I := I) f c) ∧ (reSampC (I := I) f c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0) := by
  intro Γ t c; induction c <;> intro h
  case ret | query => exact ⟨trivial, rfl⟩
  case bind ih1 ih2 | ite ih1 ih2 | caseOpt ih1 ih2 | caseSum ih1 ih2 =>
    obtain ⟨s1, q1⟩ := ih1 h.1; obtain ⟨s2, q2⟩ := ih2 h.2
    exact ⟨⟨s1, s2⟩, by simp only [reSampC, Comp.queries, q1, q2]⟩
  all_goals exact nomatch h

theorem inlR_simple_queries (I₁ : Iface S T) (Rt : RestQ S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I₁ Γ t), SimpleComp c →
      SimpleComp (Comp.inlR I₁ Rt c) ∧ (Comp.inlR I₁ Rt c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0) := by
  intro Γ t c; induction c <;> intro h
  case ret | query => exact ⟨trivial, rfl⟩
  case bind ih1 ih2 | ite ih1 ih2 | caseOpt ih1 ih2 | caseSum ih1 ih2 =>
    obtain ⟨s1, q1⟩ := ih1 h.1; obtain ⟨s2, q2⟩ := ih2 h.2
    exact ⟨⟨s1, s2⟩, by simp only [Comp.inlR, Comp.queries, q1, q2]⟩
  all_goals exact nomatch h

theorem qFree_of_exprOps {ι_o : Type} {To : OracleSpec ι_o} (tbl : OpQTbl O To) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps (fun o => tbl o = none) e → qFree tbl e = true := by
  intro Γ t e; induction e <;> intro h <;> simp_all [qFree, ExprOps]

theorem liftE_eq_ret_of_exprOps {ι_o : Type} {To : OracleSpec ι_o}
    (E : TEmbed T To) (tbl : OpQTbl O To) (stbl : SampQTbl I To)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (h : ExprOps (fun o => tbl o = none) e) :
    liftE I E tbl stbl e = .ret e := by
  have hq := qFree_of_exprOps tbl e h
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ => simp only [liftE, show (tbl o).isSome = false by rw [h.1]; rfl, Bool.false_eq_true, ↓reduceDIte, guardQ, hq, ↓reduceIte]
  | _ => simp only [liftE, guardQ, hq, ↓reduceIte]

theorem liftC_simple_queries {ι_o : Type} {To : OracleSpec ι_o}
    (E : TEmbed T To) (tbl : OpQTbl O To) (stbl : SampQTbl I To) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), SimpleComp c → CompOps (fun o => tbl o = none) c →
      SimpleComp (liftC I E tbl stbl c) ∧
      (liftC I E tbl stbl c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0) := by
  intro Γ t c; induction c <;> intro hs ho
  case ret e => simp only [liftC, liftE_eq_ret_of_exprOps E tbl stbl e ho]; exact ⟨trivial, rfl⟩
  case query _ e => simp only [liftC, qFree_of_exprOps tbl e ho, ↓reduceIte]; exact ⟨trivial, rfl⟩
  case bind ih1 ih2 =>
    obtain ⟨s1, q1⟩ := ih1 hs.1 ho.1; obtain ⟨s2, q2⟩ := ih2 hs.2 ho.2
    exact ⟨⟨s1, s2⟩, by simp only [liftC, Comp.queries, q1, q2]⟩
  case ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    obtain ⟨s1, q1⟩ := ih1 hs.1 ho.2.1; obtain ⟨s2, q2⟩ := ih2 hs.2 ho.2.2
    simp only [liftC, qFree_of_exprOps tbl b ho.1, ↓reduceIte]
    exact ⟨⟨s1, s2⟩, by simp only [Comp.queries, q1, q2]⟩
  all_goals exact nomatch hs
end Structural

section AdvSites
theorem advQuerySitesAux_length_le {r_A : Nat} :
    ∀ (u : Nat) (xs : RAMProgram r_A), (advQuerySitesAux u xs).length ≤ xs.length
  | _, [] => le_rfl
  | u, hd :: tl => by have := advQuerySitesAux_length_le (u + 1) tl; cases hd <;> simp only [advQuerySitesAux, List.length_cons] <;> bound_solve

theorem advHaltSitesAux_length_le {r_A : Nat} :
    ∀ (u : Nat) (xs : RAMProgram r_A), (advHaltSitesAux u xs).length ≤ xs.length
  | _, [] => le_rfl
  | u, hd :: tl => by have := advHaltSitesAux_length_le (u + 1) tl; cases hd <;> simp only [advHaltSitesAux, List.length_cons] <;> bound_solve
end AdvSites

end Computational.Proofs.WordRAM.Compile.Auto.StaticCaps
