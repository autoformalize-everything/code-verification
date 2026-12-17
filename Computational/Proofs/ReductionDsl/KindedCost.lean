/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.KindedQueries -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Size -- proof-setup: allow-public-import

/-!
# Per-Query-Kind Cost and Target-Query Bounds

Pointwise static-dominance lemmas for `Expr.costAt`, `Comp.costAt`, `Comp.queriesAt`,
and the per-kind query predicate `isQueryKind`.
-/

public section

set_option autoImplicit false

namespace ReductionDsl

open OracleComp

section Pointwise

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {O : Ops S} {I : Iface S T}

theorem Expr.costAt_le_cost :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), e.costAt ρ ≤ e.cost
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => le_rfl
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ | _, _, .foldrB _ a b _, ρ => by
    have := a.costAt_le_cost ρ; have := b.costAt_le_cost ρ
    simp only [Expr.costAt, Expr.cost]; omega
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ
  | _, _, .not a, ρ | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ
  | _, _, .inr a, ρ | _, _, .some a, ρ | _, _, .op _ a, ρ | _, _, .len a, ρ
  | _, _, .findB _ a _, ρ | _, _, .anyB _ a _, ρ | _, _, .mapB _ a _, ρ
  | _, _, .tconst a, ρ => by
    have := a.costAt_le_cost ρ; simp only [Expr.costAt, Expr.cost]; omega
  | _, _, .tset m i a, ρ => by
    have := m.costAt_le_cost ρ; have := i.costAt_le_cost ρ; have := a.costAt_le_cost ρ
    simp only [Expr.costAt, Expr.cost]; omega
  | _, _, .ite c a b, ρ => by
    have := c.costAt_le_cost ρ; have := a.costAt_le_cost ρ; have := b.costAt_le_cost ρ
    simp only [Expr.costAt, Expr.cost]; split <;> omega
  | _, _, .caseOpt e n s, ρ => by
    have := e.costAt_le_cost ρ; have := n.costAt_le_cost ρ; simp only [Expr.costAt, Expr.cost]
    rcases e.eval ρ with _ | x <;> dsimp only
    · omega
    · have := s.costAt_le_cost (.cons x ρ); omega
  | _, _, .caseSum e l r, ρ => by
    have := e.costAt_le_cost ρ; simp only [Expr.costAt, Expr.cost]
    rcases e.eval ρ with x | y <;> dsimp only
    · have := l.costAt_le_cost (.cons x ρ); omega
    · have := r.costAt_le_cost (.cons y ρ); omega
  | _, _, .letE e b, ρ => by
    have := e.costAt_le_cost ρ; have := b.costAt_le_cost (.cons (e.eval ρ) ρ)
    simp only [Expr.costAt, Expr.cost]; omega

theorem Comp.eval_eq_pure_of_pureEval? :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) {x : t.denote},
      c.pureEval? ρ = some x → c.eval ρ = pure x
  | _, _, .ret _, _, _, h => by simp only [Comp.pureEval?, Option.some.injEq] at h; subst h; rfl
  | _, _, .bind c k, ρ, _, h => by
    obtain ⟨y, hc, hk⟩ := Option.bind_eq_some_iff.mp h
    simp only [Comp.eval, c.eval_eq_pure_of_pureEval? ρ hc, pure_bind,
      k.eval_eq_pure_of_pureEval? (.cons y ρ) hk]
  | _, _, .ite b c d, ρ, _, h => by
    simp only [Comp.pureEval?, Comp.eval] at h ⊢
    cases hb : b.eval ρ <;> simp only [hb] at h ⊢
    · exact d.eval_eq_pure_of_pureEval? ρ h
    · exact c.eval_eq_pure_of_pureEval? ρ h
  | _, _, .caseOpt e n s, ρ, _, h => by
    simp only [Comp.pureEval?, Comp.eval] at h ⊢
    rcases he : e.eval ρ with _ | y <;> simp only [he] at h ⊢
    · exact n.eval_eq_pure_of_pureEval? ρ h
    · exact s.eval_eq_pure_of_pureEval? (.cons y ρ) h
  | _, _, .caseSum e l r, ρ, _, h => by
    simp only [Comp.pureEval?, Comp.eval] at h ⊢
    rcases he : e.eval ρ with y | y <;> simp only [he] at h ⊢
    · exact l.eval_eq_pure_of_pureEval? (.cons y ρ) h
    · exact r.eval_eq_pure_of_pureEval? (.cons y ρ) h
  | _, _, .sample _ _, _, _, h | _, _, .query _ _, _, _, h | _, _, .iter _ _ _, _, _, h
  | _, _, .findM _ _ _, _, _, h | _, _, .anyM _ _ _, _, _, h | _, _, .mapM _ _ _, _, _, h
  | _, _, .consumeFirstM _ _ _ _, _, _, h | _, _, .foldM _ _ _ _, _, _, h => by
    simp [Comp.pureEval?] at h

theorem Comp.queriesAt_eq_zero_of_pureEval? (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) {x : t.denote},
      c.pureEval? ρ = some x → c.queriesAt w ws ρ = 0
  | _, _, .ret _, _, _, _ => rfl
  | _, _, .bind c k, ρ, _, h => by
    obtain ⟨y, hc, hk⟩ := Option.bind_eq_some_iff.mp h
    simp only [Comp.queriesAt, hc, c.queriesAt_eq_zero_of_pureEval? w ws ρ hc,
      k.queriesAt_eq_zero_of_pureEval? w ws (.cons y ρ) hk]
  | _, _, .ite b c d, ρ, _, h => by
    simp only [Comp.pureEval?, Comp.queriesAt] at h ⊢
    cases hb : b.eval ρ <;> simp only [hb] at h ⊢
    · exact d.queriesAt_eq_zero_of_pureEval? w ws ρ h
    · exact c.queriesAt_eq_zero_of_pureEval? w ws ρ h
  | _, _, .caseOpt e n s, ρ, _, h => by
    simp only [Comp.pureEval?, Comp.queriesAt] at h ⊢
    rcases he : e.eval ρ with _ | y <;> simp only [he] at h ⊢
    · exact n.queriesAt_eq_zero_of_pureEval? w ws ρ h
    · exact s.queriesAt_eq_zero_of_pureEval? w ws (.cons y ρ) h
  | _, _, .caseSum e l r, ρ, _, h => by
    simp only [Comp.pureEval?, Comp.queriesAt] at h ⊢
    rcases he : e.eval ρ with y | y <;> simp only [he] at h ⊢
    · exact l.queriesAt_eq_zero_of_pureEval? w ws (.cons y ρ) h
    · exact r.queriesAt_eq_zero_of_pureEval? w ws (.cons y ρ) h
  | _, _, .sample _ _, _, _, h | _, _, .query _ _, _, _, h | _, _, .iter _ _ _, _, _, h
  | _, _, .findM _ _ _, _, _, h | _, _, .anyM _ _ _, _, _, h | _, _, .mapM _ _ _, _, _, h
  | _, _, .consumeFirstM _ _ _ _, _, _, h | _, _, .foldM _ _ _ _, _, _, h => by
    simp [Comp.pureEval?] at h

theorem Comp.costAt_le_cost :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ), c.costAt ρ ≤ c.cost
  | _, _, .ret e, ρ | _, _, .sample _ e, ρ | _, _, .query _ e, ρ | _, _, .iter _ e _, ρ
  | _, _, .findM _ e _, ρ | _, _, .anyM _ e _, ρ | _, _, .mapM _ e _, ρ
  | _, _, .consumeFirstM _ e _ _, ρ => by
    have := e.costAt_le_cost ρ; simp only [Comp.costAt, Comp.cost]; omega
  | _, _, .foldM _ l z _, ρ => by
    have := l.costAt_le_cost ρ; have := z.costAt_le_cost ρ; simp only [Comp.costAt, Comp.cost]; omega
  | _, _, .bind c k, ρ => by
    have := c.costAt_le_cost ρ; simp only [Comp.costAt, Comp.cost]
    rcases c.pureEval? ρ with _ | x <;> dsimp only
    · omega
    · have := k.costAt_le_cost (.cons x ρ); omega
  | _, _, .ite b c d, ρ => by
    have := b.costAt_le_cost ρ; have := c.costAt_le_cost ρ; have := d.costAt_le_cost ρ
    simp only [Comp.costAt, Comp.cost]; split <;> omega
  | _, _, .caseOpt e n s, ρ => by
    have := e.costAt_le_cost ρ; have := n.costAt_le_cost ρ; simp only [Comp.costAt, Comp.cost]
    rcases e.eval ρ with _ | x <;> dsimp only
    · omega
    · have := s.costAt_le_cost (.cons x ρ); omega
  | _, _, .caseSum e l r, ρ => by
    have := e.costAt_le_cost ρ; simp only [Comp.costAt, Comp.cost]
    rcases e.eval ρ with x | y <;> dsimp only
    · have := l.costAt_le_cost (.cons x ρ); omega
    · have := r.costAt_le_cost (.cons y ρ); omega

theorem Comp.queriesAt_le_queries (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      c.queriesAt w ws ρ ≤ c.queries w ws
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _
  | _, _, .iter _ _ _, _ | _, _, .findM _ _ _, _ | _, _, .anyM _ _ _, _
  | _, _, .mapM _ _ _, _ | _, _, .consumeFirstM _ _ _ _, _ | _, _, .foldM _ _ _ _, _ => le_rfl
  | _, _, .bind c k, ρ => by
    have := c.queriesAt_le_queries w ws ρ; simp only [Comp.queriesAt, Comp.queries]
    rcases c.pureEval? ρ with _ | x <;> dsimp only
    · omega
    · have := k.queriesAt_le_queries w ws (.cons x ρ); omega
  | _, _, .ite _ c d, ρ => by
    have := c.queriesAt_le_queries w ws ρ; have := d.queriesAt_le_queries w ws ρ
    simp only [Comp.queriesAt, Comp.queries]; split <;> omega
  | _, _, .caseOpt e n s, ρ => by
    have := n.queriesAt_le_queries w ws ρ; simp only [Comp.queriesAt, Comp.queries]
    rcases e.eval ρ with _ | x <;> dsimp only
    · omega
    · have := s.queriesAt_le_queries w ws (.cons x ρ); omega
  | _, _, .caseSum e l r, ρ => by
    simp only [Comp.queriesAt, Comp.queries]
    rcases e.eval ρ with x | y <;> dsimp only
    · have := l.queriesAt_le_queries w ws (.cons x ρ); omega
    · have := r.queriesAt_le_queries w ws (.cons y ρ); omega

theorem Comp.costAt_caseSum_inl {Γ : List (Ty S)} {t u v : Ty S}
    (e : Expr O Γ (.sum t u)) (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v)
    (ρ : Env Γ) {x : t.denote} (h : e.eval ρ = .inl x) :
    (Comp.caseSum e l r).costAt ρ = e.costAt ρ + l.costAt (.cons x ρ) + 1 := by
  simp [Comp.costAt, h]

theorem Comp.costAt_caseSum_inr {Γ : List (Ty S)} {t u v : Ty S}
    (e : Expr O Γ (.sum t u)) (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v)
    (ρ : Env Γ) {y : u.denote} (h : e.eval ρ = .inr y) :
    (Comp.caseSum e l r).costAt ρ = e.costAt ρ + r.costAt (.cons y ρ) + 1 := by
  simp [Comp.costAt, h]

theorem Comp.queriesAt_caseSum_inl (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty S)} {t u v : Ty S}
    (e : Expr O Γ (.sum t u)) (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v)
    (ρ : Env Γ) {x : t.denote} (h : e.eval ρ = .inl x) :
    (Comp.caseSum e l r).queriesAt w ws ρ = l.queriesAt w ws (.cons x ρ) := by
  simp [Comp.queriesAt, h]

theorem Comp.queriesAt_caseSum_inr (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty S)} {t u v : Ty S}
    (e : Expr O Γ (.sum t u)) (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v)
    (ρ : Env Γ) {y : u.denote} (h : e.eval ρ = .inr y) :
    (Comp.caseSum e l r).queriesAt w ws ρ = r.queriesAt w ws (.cons y ρ) := by
  simp [Comp.queriesAt, h]

theorem Comp.costAt_bind_of_pureEval? {Γ : List (Ty S)} {t u : Ty S}
    (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) (ρ : Env Γ) {x : t.denote}
    (h : c.pureEval? ρ = some x) :
    (Comp.bind c k).costAt ρ = c.costAt ρ + k.costAt (.cons x ρ) + 1 := by
  simp [Comp.costAt, h]

end Pointwise

/-- Predicate on `(unifSpec + G).Domain` selecting `G`-queries in bucket `i` under `kind`. -/
@[expose] def isQueryKind {κ : Type} {G : OracleSpec κ} {n : ℕ} (kind : κ → Fin n) (i : Fin n) :
    (unifSpec + G).Domain → Prop
  | .inl _ => False
  | .inr t => kind t = i

instance {κ : Type} {G : OracleSpec κ} {n : ℕ} (kind : κ → Fin n) (i : Fin n) :
    DecidablePred (isQueryKind (G := G) kind i)
  | .inl _ => isFalse id
  | .inr t => decEq (kind t) i

end ReductionDsl
