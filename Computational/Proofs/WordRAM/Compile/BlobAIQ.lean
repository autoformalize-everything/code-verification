/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.BlobAI  -- proof-setup: allow-public-import

/-! # Blob abstract interpretation with per-call side condition (`BlobAIQ`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.BlobAIQ

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface SampBaseBounded Env.baseFits_get iterM foldML)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls foldrAll)
open Interface (wireSpec wireEval gsupp AnsPred)
open GsuppFits (mem_gsupp_bind mem_gsupp_pure gsupp_query_inr_subset gsupp_coins_subset
  gsupp_findML_mem gsupp_mapML_mem gsupp_consumeFirstML_mem)
open CompXBExact (SitesOK)
open BlobAI (bfc)

variable {S : Sig} {O : Ops S}

@[expose] def OpsBaseBoundedQ (Q : (o : O.Op) → (O.dom o).denote → Prop) (Wop : ℕ) : Prop :=
  ∀ o x W, Q o x → (O.dom o).BaseFits W x → (O.cod o).BaseFits (max W Wop) (O.eval o x)

private theorem foldrAll_inv {α β : Type} (f : α → β → β) (Qc Rc : α → β → Prop)
    (Pa : α → Prop) (Pb : β → Prop) (hf : ∀ x b, Pa x → Pb b → Qc x b → Pb (f x b))
    (hR : ∀ x b, Pa x → Pb b → Qc x b → Rc x b) :
    ∀ (xs : List α) (z : β), (∀ x ∈ xs, Pa x) → Pb z → foldrAll f Qc xs z →
      foldrAll f Rc xs z ∧ Pb (xs.foldr f z)
  | [], _, _, hz, _ => ⟨trivial, hz⟩
  | x :: xs, z, hxs, hz, hc =>
    let ⟨h1, h2⟩ := foldrAll_inv f Qc Rc Pa Pb hf hR xs z
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hz hc.2
    let hx : Pa x := hxs x (by simp)
    ⟨⟨hR x _ hx h2 hc.1, h1⟩, hf x _ hx h2 hc.1⟩

private theorem Expr.baseFits_eval_q {Q : (o : O.Op) → (O.dom o).denote → Prop} {Wop W : ℕ}
    (hO : OpsBaseBoundedQ Q Wop) (hW : Wop ≤ W) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ (ρ : Env Γ), ExprCalls Q e ρ → Env.BaseFits W ρ → t.BaseFits W (e.eval ρ) := by
  have hmax : max W Wop = W := Nat.max_eq_left hW
  induction e with
  | var v => intro ρ _ hρ; exact Env.baseFits_get ρ v hρ
  | unit | bool | nat | add | sub | mulK | divK | modK | lt | eqN | not | and | none | len | anyB =>
    intros; trivial
  | ite c a b _ iha ihb =>
    intro ρ he hρ; simp only [Expr.eval]; split
    · exact iha ρ he.2.1 hρ
    · exact ihb ρ he.2.2 hρ
  | pair a b iha ihb => intro ρ he hρ; exact ⟨iha ρ he.1 hρ, ihb ρ he.2 hρ⟩
  | fst a iha => intro ρ he hρ; exact (iha ρ he hρ).1
  | snd a iha => intro ρ he hρ; exact (iha ρ he hρ).2
  | inl a iha | inr a iha | some a iha => intro ρ he hρ; exact iha ρ he hρ
  | caseOpt e n s ihe ihn ihs =>
    intro ρ he hρ; have hv := ihe ρ he.1 hρ; have h2 := he.2; simp only [Expr.eval]; split
    · next hx => rw [hx] at h2; exact ihn ρ h2 hρ
    · next x hx => rw [hx] at hv h2; exact ihs (.cons x ρ) h2 (bfc hv hρ)
  | caseSum e l r ihe ihl ihr =>
    intro ρ he hρ; have hv := ihe ρ he.1 hρ; have h2 := he.2; simp only [Expr.eval]; split
    · next x hx => rw [hx] at hv h2; exact ihl (.cons x ρ) h2 (bfc hv hρ)
    · next x hx => rw [hx] at hv h2; exact ihr (.cons x ρ) h2 (bfc hv hρ)
  | letE e b ihe ihb => intro ρ he hρ; exact ihb (.cons (e.eval ρ) ρ) he.2 (bfc (ihe ρ he.1 hρ) hρ)
  | op o a iha => intro ρ he hρ; exact hmax ▸ hO o _ W he.2 (iha ρ he.1 hρ)
  | nil => intro _ _ _ x hx; simp [Expr.eval] at hx
  | cons x l ihx ihl =>
    intro ρ he hρ y hy; rcases List.mem_cons.1 hy with rfl | hy
    · exact ihx ρ he.1 hρ
    · exact ihl ρ he.2 hρ y hy
  | take n l _ ihl => intro ρ he hρ y hy; exact ihl ρ he.2 hρ y (List.mem_of_mem_take hy)
  | appendL K a b iha ihb =>
    intro ρ he hρ y hy; rcases List.mem_append.1 (List.mem_of_mem_take hy) with hy | hy
    · exact iha ρ he.1 hρ y hy
    · exact ihb ρ he.2 hρ y hy
  | findB K l p ihl _ =>
    intro ρ he hρ; simp only [Expr.eval]
    rcases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | v
    · trivial
    · exact ihl ρ he.1 hρ v (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  | mapB K l f ihl ihf =>
    intro ρ he hρ y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ihf (.cons x ρ) (he.2 x hx) (bfc (ihl ρ he.1 hρ x (List.mem_of_mem_take hx)) hρ)
  | foldrB K l z f ihl ihz ihf =>
    intro ρ he hρ
    exact (foldrAll_inv (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (fun x acc => ExprCalls Q f (.cons x (.cons acc ρ))) (fun _ _ => True)
      (fun x => Ty.BaseFits W _ x) (fun b => Ty.BaseFits W _ b)
      (fun x b hx hb hc => ihf (.cons x (.cons b ρ)) hc (bfc hx (bfc hb hρ)))
      (fun _ _ _ _ _ => trivial) ((l.eval ρ).take K) (z.eval ρ)
      (fun x hx => ihl ρ he.1 hρ x (List.mem_of_mem_take hx)) (ihz ρ he.2.1 hρ) he.2.2).2
  | tconst a iha => intro ρ he hρ _; exact iha ρ he hρ
  | tget m i ihm _ => intro ρ he hρ; exact ihm ρ he.1 hρ _
  | tset m i a ihm _ iha =>
    intro ρ he hρ j; simp only [Expr.eval]; split
    · exact iha ρ he.2.2 hρ
    · exact ihm ρ he.1 hρ j

section Reach

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T} (A : AnsPred I) {α β : Type}

theorem mem_gsupp_bind_of {oa : OracleComp (unifSpec + wireSpec I) α}
    {f : α → OracleComp (unifSpec + wireSpec I) β} {x : α} {y : β}
    (hx : x ∈ gsupp I A oa) (hy : y ∈ gsupp I A (f x)) : y ∈ gsupp I A (oa >>= f) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM] at hx hy ⊢
  exact (mem_support_bind_iff _ _ _).2 ⟨some x, hx, by simpa using hy⟩

theorem mem_gsupp_pure_self (a : α) : a ∈ gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) := by
  simp [gsupp]

private theorem gsupp_iterM_snoc (f : α → OracleComp (unifSpec + wireSpec I) α) :
    ∀ (k : ℕ) (a y : α), y ∈ gsupp I A (iterM f (k + 1) a) →
      ∃ z ∈ gsupp I A (iterM f k a), y ∈ gsupp I A (f z)
  | 0, a, y, hy => by
    obtain ⟨z, hz, hy⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hy
    exact ⟨a, by simpa [iterM] using mem_gsupp_pure_self A a, hz⟩
  | k + 1, a, y, hy => by
    obtain ⟨z0, hz0, hy⟩ := mem_gsupp_bind hy
    obtain ⟨z, hz, hy⟩ := gsupp_iterM_snoc f k z0 y (by simpa only [iterM] using hy)
    exact ⟨z, mem_gsupp_bind_of A hz0 hz, hy⟩

theorem gsupp_foldML_snoc (f : α → β → OracleComp (unifSpec + wireSpec I) β) (x : α) :
    ∀ (xs : List α) (b y : β), y ∈ gsupp I A (foldML f b (xs ++ [x])) →
      ∃ z ∈ gsupp I A (foldML f b xs), y ∈ gsupp I A (f x z)
  | [], b, y, hy => by
    obtain ⟨z, hz, hy⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hy
    exact ⟨b, by simpa [foldML] using mem_gsupp_pure_self A b, hz⟩
  | _ :: xs, b, y, hy => by
    obtain ⟨b', hb', hy⟩ := mem_gsupp_bind hy
    obtain ⟨z, hz, hy⟩ := gsupp_foldML_snoc f x xs b' y hy
    exact ⟨z, mem_gsupp_bind_of A hb' hz, hy⟩

private theorem gsupp_iterM_reach (Pa : α → Prop) (f : α → OracleComp (unifSpec + wireSpec I) α)
    (n : ℕ) (a0 : α) (h0 : Pa a0)
    (hstep : ∀ k < n, ∀ a ∈ gsupp I A (iterM f k a0), Pa a → ∀ y ∈ gsupp I A (f a), Pa y) :
    ∀ k ≤ n, ∀ a ∈ gsupp I A (iterM f k a0), Pa a := fun k => by
  induction k with
  | zero => intro _ a ha; cases mem_gsupp_pure ha; exact h0
  | succ k ih =>
    intro hk a ha; obtain ⟨z, hz, ha⟩ := gsupp_iterM_snoc A f k a0 a ha
    exact hstep k (by omega) z hz (ih (by omega) z hz) a ha

private theorem gsupp_foldML_reach (Pb : β → Prop) (F : α → β → OracleComp (unifSpec + wireSpec I) β)
    (L : List α) (K : ℕ) (z : β) (h0 : Pb z)
    (hstep : ∀ k < K, ∀ x ∈ L.take K, ∀ acc ∈ gsupp I A (foldML F z (L.take k)), Pb acc →
      ∀ y ∈ gsupp I A (F x acc), Pb y) :
    ∀ j ≤ K, ∀ acc ∈ gsupp I A (foldML F z (L.take j)), Pb acc := fun j => by
  induction j with
  | zero => intro _ a ha; cases mem_gsupp_pure ha; exact h0
  | succ j ih =>
    intro hj a ha; rw [List.take_add_one] at ha; rcases hx : L[j]? with _ | x
    · rw [hx] at ha; exact ih (by omega) a (by simpa using ha)
    · rw [hx] at ha; obtain ⟨acc, hacc, ha⟩ := gsupp_foldML_snoc A F x (L.take j) z a (by simpa using ha)
      have hxK : x ∈ L.take K := List.mem_iff_getElem?.2 ⟨j, by rw [List.getElem?_take]; simp [show j < K by omega, hx]⟩
      exact hstep j (by omega) x hxK acc hacc (ih (by omega) acc hacc) a ha

end Reach

theorem Comp.baseFits_gsupp_q {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Q : (o : O.Op) → (O.dom o).denote → Prop} {Wop Wsamp W : ℕ}
    (hO : OpsBaseBoundedQ Q Wop) (hS : SampBaseBounded I.smp Wsamp)
    (hWop : Wop ≤ W) (hWs : Wsamp ≤ W) (A : AnsPred I)
    (hA : ∀ g x y, A g x y → (I.cod g).BaseFits W y)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    ∀ (ρ : Env Γ), SitesOK A (fun e ρ => ExprCalls Q e ρ) c ρ → Env.BaseFits W ρ →
      ∀ y ∈ gsupp I A (wireEval c ρ), t.BaseFits W y := by
  have hev := @Expr.baseFits_eval_q S O Q Wop W hO hWop
  have hmaxS : max W Wsamp = W := Nat.max_eq_left hWs
  induction c with
  | ret e => intro ρ hc hρ y hy; cases mem_gsupp_pure hy; exact hev e ρ hc hρ
  | bind c k ihc ihk =>
    intro ρ hc hρ y hy; obtain ⟨x, hx, hy⟩ := mem_gsupp_bind hy
    exact ihk _ (hc.2 x hx) (bfc (ihc ρ hc.1 hρ x hx) hρ) y hy
  | ite b c d ihc ihd =>
    intro ρ hc hρ y hy; simp only [wireEval] at hy; split at hy
    · next h => exact ihc ρ (hc.2.1 h) hρ y hy
    · next h => exact ihd ρ (hc.2.2 (by simpa using h)) hρ y hy
  | caseOpt e n s ihn ihs =>
    intro ρ hc hρ y hy; have he := hev e ρ hc.1 hρ; have h2 := hc.2; simp only [wireEval] at hy; split at hy
    · next hx => rw [hx] at h2; exact ihn ρ h2 hρ y hy
    · next x hx => rw [hx] at he h2; exact ihs _ h2 (bfc he hρ) y hy
  | caseSum e l r ihl ihr =>
    intro ρ hc hρ y hy; have he := hev e ρ hc.1 hρ; have h2 := hc.2; simp only [wireEval] at hy; split at hy
    · next x hx => rw [hx] at he h2; exact ihl _ h2 (bfc he hρ) y hy
    · next x hx => rw [hx] at he h2; exact ihr _ h2 (bfc he hρ) y hy
  | sample s e =>
    intro ρ hc hρ y hy; exact hmaxS ▸ hS s _ W (hev e ρ hc hρ) y (gsupp_coins_subset A _ hy)
  | query g e => intro ρ _ _ y hy; exact hA g _ y (gsupp_query_inr_subset A g _ hy)
  | iter n e body ihb =>
    intro ρ hc hρ y hy
    exact gsupp_iterM_reach A (fun a => Ty.BaseFits W _ a) (fun a => wireEval body (.cons a ρ)) n
      (e.eval ρ) (hev e ρ hc.1 hρ) (fun k hk a ha hfa y hy => ihb _ (hc.2 k hk a ha) (bfc hfa hρ) y hy) n le_rfl y hy
  | findM K l p _ =>
    intro ρ hc hρ y hy; have hl := hev l ρ hc.1 hρ; rcases y with _ | v
    · trivial
    · exact hl v (List.mem_of_mem_take (gsupp_findML_mem A _ _ v hy))
  | anyM => intros; trivial
  | mapM K l f ihf =>
    intro ρ hc hρ y hy; have hl := hev l ρ hc.1 hρ
    obtain ⟨-, hm⟩ := gsupp_mapML_mem A _ _ y hy; intro z hz
    obtain ⟨x, hx, hz⟩ := hm z hz; exact ihf _ (hc.2 x hx) (bfc (hl x (List.mem_of_mem_take hx)) hρ) z hz
  | consumeFirstM K l p mk _ =>
    intro ρ hc hρ y hy; have hl := hev l ρ hc.1 hρ
    obtain ⟨-, hm⟩ := gsupp_consumeFirstML_mem A _ _ _ y hy
    refine ⟨trivial, fun z hz => ?_⟩; obtain ⟨x, hx, rfl | rfl⟩ := hm z hz
    · exact hl _ (List.mem_of_mem_take hx)
    · exact hev mk _ (hc.2 x hx).2 (bfc (hl x (List.mem_of_mem_take hx)) hρ)
  | foldM K l z f ihf =>
    intro ρ hc hρ y hy; have hl := hev l ρ hc.1 hρ
    exact gsupp_foldML_reach A (fun b => Ty.BaseFits W _ b)
      (fun x acc => wireEval f (.cons x (.cons acc ρ))) (l.eval ρ) K (z.eval ρ) (hev z ρ hc.2.1 hρ)
      (fun k hk x hx acc hacc hb y hy =>
        ihf _ (hc.2.2 k hk x hx acc hacc) (bfc (hl x (List.mem_of_mem_take hx)) (bfc hb hρ)) y hy) K le_rfl y hy

end Computational.Proofs.WordRAM.Compile.BlobAIQ
