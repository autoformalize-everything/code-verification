/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.Soundness -- proof-setup: allow-public-import

/-!
# ReductionDsl Size Bounds

Proves size bounds (`Ty.Fits`) and leaf-width helpers (`Ty.BaseFits`) for evaluated `ReductionDsl`
expressions, programs, and reductions under `OpsSizeHonest` and `SampSizeHonest`.
-/

public section

namespace ReductionDsl

variable {S : Sig}

theorem Ty.fits_mono {B B' : ℕ} (h : B ≤ B') :
    ∀ (t : Ty S) (x : t.denote), t.Fits B x → t.Fits B' x
  | .base _, _, hx | .nat, _, hx => by simp only [Ty.Fits] at hx ⊢; omega
  | .unit, _, _ | .bool, _, _ | .opt _, none, _ => trivial
  | .opt t, some a, hx | .sum t _, .inl a, hx => Ty.fits_mono h t a hx
  | .sum _ u, .inr b, hx => Ty.fits_mono h u b hx
  | .prod t u, _, hx => ⟨Ty.fits_mono h t _ hx.1, Ty.fits_mono h u _ hx.2⟩
  | .list t, _, hx =>
    ⟨by simp only [Ty.Fits] at hx ⊢; omega, fun x hm => Ty.fits_mono h t x (hx.2 x hm)⟩
  | .tbl t, _, hx => fun i => Ty.fits_mono h t _ (hx i)

@[expose] def Env.Fits (B : ℕ) : {Γ : List (Ty S)} → Env Γ → Prop
  | _, .nil => True
  | _, .cons (t := t) x ρ => t.Fits B x ∧ Env.Fits B ρ

theorem Env.fits_cons {B : ℕ} {Γ : List (Ty S)} {t : Ty S} {x : t.denote} {ρ : Env Γ}
    (hx : t.Fits B x) (hρ : Env.Fits B ρ) : Env.Fits B (.cons x ρ) := ⟨hx, hρ⟩

theorem Env.fits_mono {B B' : ℕ} (h : B ≤ B') :
    ∀ {Γ : List (Ty S)} (ρ : Env Γ), Env.Fits B ρ → Env.Fits B' ρ
  | _, .nil, _ => trivial
  | _, .cons (t := t) x ρ, hρ => ⟨Ty.fits_mono h t x hρ.1, Env.fits_mono h ρ hρ.2⟩

theorem Env.fits_get {B : ℕ} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (ρ : Env Γ) (v : Var Γ t), Env.Fits B ρ → t.Fits B (ρ.get v)
  | _, _, .cons _ _, .zero, hρ => hρ.1
  | _, _, .cons _ ρ, .succ v, hρ => Env.fits_get ρ v hρ.2

/-! ## Bit-length arithmetic -/

theorem lt_two_pow_bits (n : ℕ) : n < 2 ^ bits n := Nat.lt_pow_succ_log_self (by norm_num) n

theorem one_le_bits (n : ℕ) : 1 ≤ bits n := by unfold bits; omega

theorem bits_le_of_lt {n k : ℕ} (h : n < 2 ^ k) (hk : 1 ≤ k) : bits n ≤ k := by
  unfold bits
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; omega
  · have := Nat.log_lt_of_lt_pow (b := 2) hn.ne' h; omega

theorem bits_mono {a b : ℕ} (h : a ≤ b) : bits a ≤ bits b := by
  unfold bits; have := Nat.log_mono_right (b := 2) h; omega

theorem bits_add (a b : ℕ) : bits (a + b) ≤ max (bits a) (bits b) + 1 := by
  apply bits_le_of_lt _ (by omega)
  have ha := lt_two_pow_bits a; have hb := lt_two_pow_bits b
  have h1 : 2 ^ bits a ≤ 2 ^ max (bits a) (bits b) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h2 : 2 ^ bits b ≤ 2 ^ max (bits a) (bits b) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  rw [pow_succ]; omega

theorem bits_mul (k a : ℕ) : bits (k * a) ≤ bits k + bits a := by
  apply bits_le_of_lt _ (by have := one_le_bits k; omega)
  rw [pow_add]; exact Nat.mul_lt_mul'' (lt_two_pow_bits k) (lt_two_pow_bits a)

theorem bits_le_succ (n : ℕ) : bits n ≤ n + 1 := by
  unfold bits; have := Nat.log_le_self 2 n; omega

private theorem pos_of_mem_take {α : Type} {K : ℕ} {l : List α} {x : α}
    (h : x ∈ l.take K) : 1 ≤ K := by
  rcases Nat.eq_zero_or_pos K with rfl | h'
  · simp at h
  · exact h'

/-! ## Expressions -/

theorem OpsSizeHonest.sum {O₁ O₂ : Ops S} (h₁ : OpsSizeHonest O₁) (h₂ : OpsSizeHonest O₂) :
    OpsSizeHonest (O₁.sum O₂)
  | .inl o, x, B, hx => h₁ o x B hx
  | .inr o, x, B, hx => h₂ o x B hx

theorem foldr_fits {α β : Type} (P : ℕ → β → Prop) (Q : α → Prop) (D : ℕ) (f : α → β → β)
    (hf : ∀ A x b, Q x → P A b → P (A + D) (f x b)) :
    ∀ (l : List α) (A : ℕ) (z : β), (∀ x ∈ l, Q x) → P A z → P (A + l.length * D) (l.foldr f z)
  | [], _, _, _, hz => by simpa using hz
  | x :: l, A, z, hl, hz => by
    have := hf _ x _ (hl x (by simp))
      (foldr_fits P Q D f hf l A z (fun y hy => hl y (by simp [hy])) hz)
    simp only [List.foldr_cons, List.length_cons]
    rwa [show A + (l.length + 1) * D = A + l.length * D + D by ring]

theorem Expr.fits_eval {O : Ops S} (hO : OpsSizeHonest O) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : ∀ (B : ℕ) (ρ : Env Γ), Env.Fits B ρ → t.Fits (B + e.cost) (e.eval ρ) := by
  induction e with
  | var v => intro B ρ hρ; exact Ty.fits_mono (by omega) _ _ (Env.fits_get ρ v hρ)
  | unit | bool | lt | eqN | not | and | none | anyB | nil => intros; simp [Ty.Fits, Expr.eval]
  | nat _ => intro _ _ _; simp only [Ty.Fits, Expr.eval, Expr.cost]; omega
  | add a b iha ihb =>
    intro B ρ hρ
    have := iha B ρ hρ; have := ihb B ρ hρ; have := bits_add (a.eval ρ) (b.eval ρ)
    simp only [Ty.Fits, Expr.eval, Expr.cost] at *; omega
  | sub a b iha _ =>
    intro B ρ hρ; have := iha B ρ hρ; have := bits_mono (Nat.sub_le (a.eval ρ) (b.eval ρ))
    simp only [Ty.Fits, Expr.eval, Expr.cost] at *; omega
  | mulK k a iha =>
    intro B ρ hρ; have := iha B ρ hρ; have := bits_mul k (a.eval ρ)
    simp only [Ty.Fits, Expr.eval, Expr.cost] at *; omega
  | divK k a iha =>
    intro B ρ hρ; have := iha B ρ hρ; have := bits_mono (Nat.div_le_self (a.eval ρ) k)
    simp only [Ty.Fits, Expr.eval, Expr.cost] at *; omega
  | modK k a iha =>
    intro B ρ hρ; have := iha B ρ hρ; have := bits_mono (Nat.mod_le (a.eval ρ) k)
    simp only [Ty.Fits, Expr.eval, Expr.cost] at *; omega
  | ite _ _ _ _ iha ihb =>
    intro B ρ hρ; simp only [Expr.eval, Expr.cost]; split
    · exact Ty.fits_mono (by omega) _ _ (iha B ρ hρ)
    · exact Ty.fits_mono (by omega) _ _ (ihb B ρ hρ)
  | pair _ _ iha ihb =>
    intro B ρ hρ
    exact ⟨Ty.fits_mono (by simp only [Expr.cost]; omega) _ _ (iha B ρ hρ),
      Ty.fits_mono (by simp only [Expr.cost]; omega) _ _ (ihb B ρ hρ)⟩
  | fst _ iha =>
    intro B ρ hρ; exact Ty.fits_mono (by simp only [Expr.cost]; omega) _ _ (iha B ρ hρ).1
  | snd _ iha =>
    intro B ρ hρ; exact Ty.fits_mono (by simp only [Expr.cost]; omega) _ _ (iha B ρ hρ).2
  | inl _ iha | inr _ iha | some _ iha =>
    intro B ρ hρ; exact Ty.fits_mono (by simp only [Expr.cost]; omega) _ _ (iha B ρ hρ)
  | caseOpt _ _ _ ihe ihn ihs =>
    intro B ρ hρ; have he := ihe B ρ hρ; simp only [Expr.eval, Expr.cost]; split
    · exact Ty.fits_mono (by omega) _ _ (ihn B ρ hρ)
    · next x hx =>
      rw [hx] at he
      exact Ty.fits_mono (by omega) _ _ (ihs _ _ (Env.fits_cons he (Env.fits_mono (by omega) ρ hρ)))
  | caseSum _ _ _ ihe ihl ihr =>
    intro B ρ hρ; have he := ihe B ρ hρ; simp only [Expr.eval, Expr.cost]; split
    · next x hx =>
      rw [hx] at he
      exact Ty.fits_mono (by omega) _ _ (ihl _ _ (Env.fits_cons he (Env.fits_mono (by omega) ρ hρ)))
    · next x hx =>
      rw [hx] at he
      exact Ty.fits_mono (by omega) _ _ (ihr _ _ (Env.fits_cons he (Env.fits_mono (by omega) ρ hρ)))
  | letE _ _ ihe ihb =>
    intro B ρ hρ
    exact Ty.fits_mono (by simp only [Expr.cost]; omega) _ _
      (ihb _ _ (Env.fits_cons (ihe B ρ hρ) (Env.fits_mono (by omega) ρ hρ)))
  | op o _ iha =>
    intro B ρ hρ
    exact Ty.fits_mono (by simp only [Expr.cost]; omega) _ _ (hO o _ _ (iha B ρ hρ))
  | cons _ _ ihx ihl =>
    intro B ρ hρ; have hx := ihx B ρ hρ; have hl := ihl B ρ hρ
    simp only [Ty.Fits, Expr.eval, Expr.cost, List.length_cons, List.mem_cons] at hl ⊢
    refine ⟨by omega, ?_⟩
    rintro y (rfl | hy)
    · exact Ty.fits_mono (by omega) _ _ hx
    · exact Ty.fits_mono (by omega) _ _ (hl.2 y hy)
  | len l ihl =>
    intro B ρ hρ; have hl := ihl B ρ hρ; have := bits_le_succ (l.eval ρ).length
    simp only [Ty.Fits, Expr.eval, Expr.cost] at hl ⊢; omega
  | take n l _ ihl =>
    intro B ρ hρ; have hl := ihl B ρ hρ
    simp only [Ty.Fits, Expr.eval, Expr.cost] at hl ⊢
    exact ⟨by have := List.length_take_le' (n.eval ρ) (l.eval ρ); omega,
      fun y hy => Ty.fits_mono (by omega) _ _ (hl.2 y (List.mem_of_mem_take hy))⟩
  | appendL K a b iha ihb =>
    intro B ρ hρ; have ha := iha B ρ hρ; have hb := ihb B ρ hρ
    simp only [Ty.Fits, Expr.eval, Expr.cost] at ha hb ⊢
    refine ⟨by have := List.length_take_le K (a.eval ρ ++ b.eval ρ); omega, fun y hy => ?_⟩
    rcases List.mem_append.1 (List.mem_of_mem_take hy) with hy | hy
    · exact Ty.fits_mono (by omega) _ _ (ha.2 y hy)
    · exact Ty.fits_mono (by omega) _ _ (hb.2 y hy)
  | findB K l p ihl _ =>
    intro B ρ hρ; have hl := ihl B ρ hρ; simp only [Ty.Fits] at hl; simp only [Expr.eval, Expr.cost]
    rcases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | v
    · trivial
    · exact Ty.fits_mono (by omega) _ _
        (hl.2 v (List.mem_of_mem_take (List.mem_of_find?_eq_some hf)))
  | mapB K l f ihl ihf =>
    intro B ρ hρ; have hl := ihl B ρ hρ; simp only [Ty.Fits] at hl
    simp only [Ty.Fits, Expr.eval, Expr.cost, List.length_map, List.mem_map]
    have hK : K ≤ K * (f.cost + 1) := Nat.le_mul_of_pos_right K (by omega)
    refine ⟨by have := List.length_take_le K (l.eval ρ); omega, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    have hfK := Nat.le_mul_of_pos_left (f.cost + 1) (pos_of_mem_take hx)
    exact Ty.fits_mono (by omega) _ _ (ihf _ _
      (Env.fits_cons (hl.2 x (List.mem_of_mem_take hx)) (Env.fits_mono (by omega) ρ hρ)))
  | foldrB K l z f ihl ihz ihf =>
    intro B ρ hρ; have hl := ihl B ρ hρ; have hz := ihz B ρ hρ
    simp only [Ty.Fits] at hl; simp only [Expr.eval, Expr.cost]
    have key := foldr_fits (fun A b => B + l.cost ≤ A ∧ Ty.Fits A _ b)
      (fun x => Ty.Fits (B + l.cost) _ x) (f.cost + 1)
      (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (fun _ _ _ hx hb => ⟨by omega, Ty.fits_mono (by omega) _ _ (ihf _ _ (Env.fits_cons
        (Ty.fits_mono hb.1 _ _ hx) (Env.fits_cons hb.2 (Env.fits_mono (by omega) ρ hρ))))⟩)
      ((l.eval ρ).take K) (B + l.cost + z.cost) (z.eval ρ)
      (fun x hx => hl.2 x (List.mem_of_mem_take hx))
      ⟨by omega, Ty.fits_mono (by omega) _ _ hz⟩
    have hlen := Nat.mul_le_mul_right (f.cost + 1) (List.length_take_le K (l.eval ρ))
    exact Ty.fits_mono (by omega) _ _ key.2
  | tconst _ iha =>
    intro B ρ hρ _; exact Ty.fits_mono (by simp only [Expr.cost]; omega) _ _ (iha B ρ hρ)
  | tget _ _ ihm _ =>
    intro B ρ hρ; exact Ty.fits_mono (by simp only [Expr.cost]; omega) _ _ (ihm B ρ hρ _)
  | tset _ _ _ ihm _ iha =>
    intro B ρ hρ j; simp only [Expr.eval, Expr.cost]; split
    · exact Ty.fits_mono (by omega) _ _ (iha B ρ hρ)
    · exact Ty.fits_mono (by omega) _ _ (ihm B ρ hρ j)

/-! ## Programs -/

section Loops

open OracleComp

variable {ι : Type} {T : OracleSpec ι} {α β : Type}

theorem findML_mem (p : α → OracleComp T Bool) :
    ∀ (xs : List α) (v : α), some v ∈ support (findML p xs) → v ∈ xs
  | [], _, h => by simp [findML] at h
  | x :: xs, v, h => by
    simp only [findML, mem_support_bind_iff] at h
    obtain ⟨_, -, h⟩ := h; split at h
    · simp at h; simp [h]
    · exact List.mem_cons_of_mem _ (findML_mem p xs v h)

theorem mapML_mem (f : α → OracleComp T β) :
    ∀ (xs : List α) (ys : List β), ys ∈ support (mapML f xs) →
      ys.length = xs.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, y ∈ support (f x)
  | [], ys, h => by simp [mapML] at h; simp [h]
  | x :: xs, ys, h => by
    simp only [mapML, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨y, hy, ys', hys', rfl⟩ := h
    obtain ⟨hl, hm⟩ := mapML_mem f xs ys' hys'
    refine ⟨by simp [hl], ?_⟩
    rintro z (_ | ⟨_, hz⟩)
    · exact ⟨x, by simp, hy⟩
    · obtain ⟨x', hx', hz'⟩ := hm z hz; exact ⟨x', by simp [hx'], hz'⟩

theorem consumeFirstML_mem (p : α → OracleComp T Bool) (mk : α → α) :
    ∀ (xs : List α) (r : Bool × List α), r ∈ support (consumeFirstML p mk xs) →
      r.2.length = xs.length ∧ ∀ y ∈ r.2, ∃ x ∈ xs, y = x ∨ y = mk x
  | [], r, h => by simp [consumeFirstML] at h; simp [h]
  | x :: xs, r, h => by
    simp only [consumeFirstML, mem_support_bind_iff] at h
    obtain ⟨_, -, h⟩ := h; split at h
    · simp only [support_pure, Set.mem_singleton_iff] at h; subst h
      refine ⟨by simp, ?_⟩
      rintro y (_ | ⟨_, hy⟩)
      · exact ⟨x, by simp, Or.inr rfl⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, Or.inl rfl⟩
    · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
      obtain ⟨r', hr', rfl⟩ := h
      obtain ⟨hl, hm⟩ := consumeFirstML_mem p mk xs r' hr'
      refine ⟨by simp [hl], ?_⟩
      rintro y (_ | ⟨_, hy⟩)
      · exact ⟨x, by simp, Or.inl rfl⟩
      · obtain ⟨x', hx', h'⟩ := hm y hy; exact ⟨x', by simp [hx'], h'⟩

theorem foldML_fits (P : ℕ → β → Prop) (Q : α → Prop) (D : ℕ) (f : α → β → OracleComp T β)
    (hf : ∀ A x b, Q x → P A b → ∀ b' ∈ support (f x b), P (A + D) b') :
    ∀ (xs : List α) (A : ℕ) (b : β), (∀ x ∈ xs, Q x) → P A b →
      ∀ y ∈ support (foldML f b xs), P (A + xs.length * D) y
  | [], _, _, _, hb, _, hy => by simp [foldML] at hy; subst hy; simpa using hb
  | x :: xs, A, b, hxs, hb, y, hy => by
    simp only [foldML, mem_support_bind_iff] at hy
    obtain ⟨b', hb', hy⟩ := hy
    have := foldML_fits P Q D f hf xs (A + D) b' (fun z hz => hxs z (by simp [hz]))
      (hf A x b (hxs x (by simp)) hb b' hb') y hy
    simp only [List.length_cons]
    rwa [show A + (xs.length + 1) * D = A + D + xs.length * D by ring]

theorem iterM_fits (P : ℕ → α → Prop) (D : ℕ) (f : α → OracleComp T α)
    (hf : ∀ A a, P A a → ∀ y ∈ support (f a), P (A + D) y) :
    ∀ (n A : ℕ) (a : α), P A a → ∀ y ∈ support (iterM f n a), P (A + n * D) y
  | 0, _, _, ha, _, hy => by simp [iterM] at hy; subst hy; simpa using ha
  | n + 1, A, a, ha, y, hy => by
    simp only [iterM, mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    have := iterM_fits P D f hf n (A + D) z (hf A a ha z hz) y hy
    rwa [show A + (n + 1) * D = A + D + n * D by ring]

end Loops

theorem SampSizeHonest.empty : SampSizeHonest (Samplers.empty (S := S)) := fun s => s.elim

theorem SampSizeHonest.sum {X₁ X₂ : Samplers S} (h₁ : SampSizeHonest X₁)
    (h₂ : SampSizeHonest X₂) : SampSizeHonest (X₁.sum X₂)
  | .inl s, x, B, hx => h₁ s x B hx
  | .inr s, x, B, hx => h₂ s x B hx

variable {ι : Type} {T : OracleSpec ι} {O : Ops S} {I : Iface S T}

theorem Iface.support_liftP_subset (I : Iface S T) {α : Type} (p : ProbComp α) :
    support (I.liftP p) ⊆ support p := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp [Iface.liftP]
  | query_bind t _ ih =>
    intro y hy
    simp only [Iface.liftP, simulateQ_query_bind, mem_support_bind_iff] at hy
    obtain ⟨u, -, hy⟩ := hy
    exact (mem_support_bind_iff _ _ _).2 ⟨u, (OracleComp.mem_support_liftM_iff _ _).2 ⟨u, rfl⟩,
      ih u hy⟩

abbrev Comp.nq {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) : ℕ :=
  c.queries (fun _ => 1) (fun _ => 1)

/-- Every value returned by `c.eval ρ` fits the input bound plus `c.cost + c.nq * aB`. -/
theorem Comp.fits_eval (hO : OpsSizeHonest O) (hS : SampSizeHonest I.smp) (aB : ℕ)
    (hq : ∀ g x u, (I.cod g).Fits aB (I.dec g x u))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    ∀ (B : ℕ) (ρ : Env Γ), Env.Fits B ρ → ∀ y ∈ support (c.eval ρ),
      t.Fits (B + c.cost + c.nq * aB) y := by
  induction c with
  | ret e =>
    intro B ρ hρ y hy
    simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hy; subst hy
    exact Ty.fits_mono (by simp only [Comp.cost]; omega) _ _ (Expr.fits_eval hO e B ρ hρ)
  | bind c k ihc ihk =>
    intro B ρ hρ y hy
    simp only [Comp.eval, mem_support_bind_iff] at hy
    obtain ⟨x, hx, hy⟩ := hy
    have h2 := ihk _ _ (Env.fits_cons (ihc B ρ hρ x hx) (Env.fits_mono (by omega) ρ hρ)) y hy
    exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries, Nat.add_mul]; omega) _ _ h2
  | ite _ c d ihc ihd =>
    intro B ρ hρ y hy
    have hl := Nat.mul_le_mul_right aB (le_max_left c.nq d.nq)
    have hr := Nat.mul_le_mul_right aB (le_max_right c.nq d.nq)
    simp only [Comp.eval] at hy; split at hy
    · exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega) _ _
        (ihc B ρ hρ y hy)
    · exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega) _ _
        (ihd B ρ hρ y hy)
  | caseOpt e n s ihn ihs =>
    intro B ρ hρ y hy; have he := Expr.fits_eval hO e B ρ hρ
    have hl := Nat.mul_le_mul_right aB (le_max_left n.nq s.nq)
    have hr := Nat.mul_le_mul_right aB (le_max_right n.nq s.nq)
    simp only [Comp.eval] at hy; split at hy
    · exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega) _ _
        (ihn B ρ hρ y hy)
    · next x hx =>
      rw [hx] at he
      exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega) _ _
        (ihs _ _ (Env.fits_cons he (Env.fits_mono (by omega) ρ hρ)) y hy)
  | caseSum e l r ihl ihr =>
    intro B ρ hρ y hy; have he := Expr.fits_eval hO e B ρ hρ
    have hl := Nat.mul_le_mul_right aB (le_max_left l.nq r.nq)
    have hr := Nat.mul_le_mul_right aB (le_max_right l.nq r.nq)
    simp only [Comp.eval] at hy; split at hy
    · next x hx =>
      rw [hx] at he
      exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega) _ _
        (ihl _ _ (Env.fits_cons he (Env.fits_mono (by omega) ρ hρ)) y hy)
    · next x hx =>
      rw [hx] at he
      exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega) _ _
        (ihr _ _ (Env.fits_cons he (Env.fits_mono (by omega) ρ hρ)) y hy)
  | sample s e =>
    intro B ρ hρ y hy; simp only [Comp.eval] at hy
    have := hS s _ _ (Expr.fits_eval hO e B ρ hρ) y (I.support_liftP_subset _ hy)
    exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries]; omega) _ _ this
  | query g _ =>
    intro B ρ _ y hy; simp only [Comp.eval, support_map, Set.mem_image] at hy
    obtain ⟨u, -, rfl⟩ := hy
    exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries]; omega) _ _ (hq g _ u)
  | iter n e body ihb =>
    intro B ρ hρ y hy; simp only [Comp.eval] at hy
    have key := iterM_fits (fun A a => B ≤ A ∧ Ty.Fits A _ a) (body.cost + body.nq * aB)
      (fun a => body.eval (.cons a ρ))
      (fun _ _ ha y hy => ⟨by omega, Ty.fits_mono (by omega) _ _ (ihb _ _
        (Env.fits_cons ha.2 (Env.fits_mono ha.1 ρ hρ)) y hy)⟩)
      n (B + e.cost) (e.eval ρ) ⟨by omega, Expr.fits_eval hO e B ρ hρ⟩ y hy
    have e1 : n * (body.cost + body.nq * aB) = n * body.cost + n * body.nq * aB := by ring
    have e2 : n * (body.cost + 1) = n * body.cost + n := by ring
    exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega) _ _ key.2
  | findM K l _ _ =>
    intro B ρ hρ y hy; have hl := Expr.fits_eval hO l B ρ hρ
    simp only [Ty.Fits] at hl; simp only [Comp.eval] at hy
    rcases y with _ | v
    · trivial
    · exact Ty.fits_mono (by simp only [Comp.cost]; omega) _ _
        (hl.2 v (List.mem_of_mem_take (findML_mem _ _ v hy)))
  | anyM => intros; trivial
  | mapM K l f ihf =>
    intro B ρ hρ y hy; have hl := Expr.fits_eval hO l B ρ hρ
    simp only [Ty.Fits] at hl; simp only [Comp.eval] at hy
    obtain ⟨hlen, hm⟩ := mapML_mem _ _ y hy
    have := List.length_take_le' K (l.eval ρ)
    refine ⟨by simp only [Comp.cost]; omega, fun z hz => ?_⟩
    obtain ⟨x, hx, hz⟩ := hm z hz
    have hK1 := pos_of_mem_take hx
    have h1 := Nat.le_mul_of_pos_left (f.cost + 1) hK1
    have h2 : f.nq * aB ≤ K * f.nq * aB := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hK1
    exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega) _ _
      (ihf _ _ (Env.fits_cons (hl.2 x (List.mem_of_mem_take hx))
        (Env.fits_mono (by omega) ρ hρ)) z hz)
  | consumeFirstM K l p mk _ =>
    intro B ρ hρ y hy; have hl := Expr.fits_eval hO l B ρ hρ
    simp only [Ty.Fits] at hl; simp only [Comp.eval] at hy
    obtain ⟨hlen, hm⟩ := consumeFirstML_mem _ _ _ y hy
    have := List.length_take_le' K (l.eval ρ)
    refine ⟨trivial, by simp only [Comp.cost]; omega, fun z hz => ?_⟩
    obtain ⟨x, hx, rfl | rfl⟩ := hm z hz
    · exact Ty.fits_mono (by simp only [Comp.cost]; omega) _ _ (hl.2 _ (List.mem_of_mem_take hx))
    · have h1 := Nat.le_mul_of_pos_left (p.cost + mk.cost + 1) (pos_of_mem_take hx)
      exact Ty.fits_mono (by simp only [Comp.cost]; omega) _ _
        (Expr.fits_eval hO mk _ _ (Env.fits_cons (hl.2 x (List.mem_of_mem_take hx))
          (Env.fits_mono (by omega) ρ hρ)))
  | foldM K l z f ihf =>
    intro B ρ hρ y hy
    have hl := Expr.fits_eval hO l B ρ hρ; have hz := Expr.fits_eval hO z B ρ hρ
    simp only [Ty.Fits] at hl; simp only [Comp.eval] at hy
    have key := foldML_fits (fun A b => B + l.cost ≤ A ∧ Ty.Fits A _ b)
      (fun x => Ty.Fits (B + l.cost) _ x) (f.cost + f.nq * aB)
      (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (fun _ _ _ hx hb b' hb' => ⟨by omega, Ty.fits_mono (by omega) _ _ (ihf _ _
        (Env.fits_cons (Ty.fits_mono hb.1 _ _ hx) (Env.fits_cons hb.2
          (Env.fits_mono (by omega) ρ hρ))) b' hb')⟩)
      ((l.eval ρ).take K) (B + l.cost + z.cost) (z.eval ρ)
      (fun x hx => hl.2 x (List.mem_of_mem_take hx))
      ⟨by omega, Ty.fits_mono (by omega) _ _ hz⟩ y hy
    have hK := Nat.mul_le_mul_right (f.cost + f.nq * aB) (List.length_take_le K (l.eval ρ))
    have e1 : K * (f.cost + f.nq * aB) = K * f.cost + K * f.nq * aB := by ring
    have e2 : K * (f.cost + 1) = K * f.cost + K := by ring
    exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega) _ _ key.2

/-! ## Reductions -/

section Reductions

open OracleComp

theorem Env.fits_pair {B₁ B₂ : ℕ} {t u : Ty S} {x : t.denote} {y : u.denote}
    (hx : t.Fits B₁ x) (hy : u.Fits B₂ y) :
    Env.Fits (B₁ + B₂) (.cons x (.cons y .nil)) :=
  ⟨Ty.fits_mono (by omega) _ _ hx, Ty.fits_mono (by omega) _ _ hy, trivial⟩

theorem Env.fits_triple {B₁ B₂ B₃ : ℕ} {t u v : Ty S} {x : t.denote} {y : u.denote} {z : v.denote}
    (hx : t.Fits B₁ x) (hy : u.Fits B₂ y) (hz : v.Fits B₃ z) :
    Env.Fits (B₁ + B₂ + B₃) (.cons x (.cons y (.cons z .nil))) :=
  ⟨Ty.fits_mono (by omega) _ _ hx, Ty.fits_mono (by omega) _ _ hy,
    Ty.fits_mono (by omega) _ _ hz, trivial⟩

abbrev CostedReduction.nq {κ : Type} {G : OracleSpec κ}
    {C : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G C rIn aIn aOut out) (qAdv : ℕ) : ℕ :=
  R.totalQueries (fun _ => 1) (fun _ => 1) qAdv

abbrev TwoStageCostedReduction.nq {κ : Type} {G : OracleSpec κ}
    {C : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (qAdv : ℕ) : ℕ :=
  R.totalQueries (fun _ => 1) (fun _ => 1) qAdv

theorem CostedReduction.fits_simulateQ {κ : Type} {G : OracleSpec κ} {C : GameCodec S G}
    {rIn aIn aOut out : Ty S} (R : CostedReduction O I G C rIn aIn aOut out)
    (hO : OpsSizeHonest O) (hS : SampSizeHonest I.smp) (aB : ℕ)
    (hq : ∀ g x u, (I.cod g).Fits aB (I.dec g x u))
    (qB : ℕ) (henc : ∀ t, C.Q.Fits qB (C.qenc t)) :
    ∀ {α : Type} {oa : OracleComp (unifSpec + G) α} {qAdv : ℕ},
      oa.IsQueryBoundP (isGameQuery (G := G)) qAdv →
      ∀ (B : ℕ) (s : R.σ.denote), R.σ.Fits B s →
        ∀ r ∈ support ((simulateQ R.impl oa).run s),
          R.σ.Fits (B + qAdv * (qB + R.handle.cost + R.handle.nq * aB)) r.2 := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _ _ B s hs r hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact Ty.fits_mono (by omega) _ _ hs
  | query_bind q mx ih =>
    intro qAdv hb B s hs r hr
    rw [isQueryBoundP_query_bind_iff] at hb
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at hr
    obtain ⟨⟨v, s'⟩, hstep, hr⟩ := hr
    cases q with
    | inl n =>
      simp only [CostedReduction.impl, handlerImpl, StateT.run_lift, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hstep
      obtain ⟨_, -, hvs⟩ := hstep; cases hvs
      exact ih v (hb.2 v) B s hs r hr
    | inr t =>
      have hpos : 0 < qAdv := hb.1.resolve_left (by simp [isGameQuery])
      obtain ⟨m, rfl⟩ : ∃ m, qAdv = m + 1 := ⟨qAdv - 1, by omega⟩
      simp only [CostedReduction.impl, handlerImpl, StateT.run_mk, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hstep
      obtain ⟨⟨ans, s₁⟩, hstep, hvs⟩ := hstep; cases hvs
      have hs₁ := (Comp.fits_eval hO hS aB hq R.handle (B + qB) _
        (Env.fits_pair hs (henc t)) (ans, s₁) hstep).2
      have hrec := ih (C.rdec t ans) (by simpa [isGameQuery] using hb.2 (C.rdec t ans))
        _ s₁ hs₁ r hr
      exact Ty.fits_mono (by rw [Nat.succ_mul]; omega) _ _ hrec

/-- Every output of `R.eval A x` fits `B + aAdvB + qAdv * qB + R.totalCost qAdv + R.nq qAdv * aB`. -/
theorem CostedReduction.fits_eval {κ : Type} {G : OracleSpec κ} {C : GameCodec S G}
    {rIn aIn aOut out : Ty S} (R : CostedReduction O I G C rIn aIn aOut out)
    (hO : OpsSizeHonest O) (hS : SampSizeHonest I.smp) (aB : ℕ)
    (hq : ∀ g x u, (I.cod g).Fits aB (I.dec g x u))
    (qB : ℕ) (henc : ∀ t, C.Q.Fits qB (C.qenc t))
    (aAdvB : ℕ) (hA : ∀ v : aOut.denote, aOut.Fits aAdvB v)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (qAdv B : ℕ)
    (hb : ∀ a, (A a).IsQueryBoundP (isGameQuery (G := G)) qAdv)
    (x : rIn.denote) (hx : rIn.Fits B x) :
    ∀ y ∈ support (R.eval A x),
      out.Fits (B + aAdvB + qAdv * qB + R.totalCost qAdv + R.nq qAdv * aB) y := by
  intro y hy
  simp only [CostedReduction.eval, mem_support_bind_iff] at hy
  obtain ⟨⟨oAdv, s₀⟩, hs₀, ⟨outAdv, s₁⟩, hs₁, hy⟩ := hy
  have h0 := (Comp.fits_eval hO hS aB hq R.init B (.cons x .nil) ⟨hx, trivial⟩ (oAdv, s₀) hs₀).2
  have h1 := R.fits_simulateQ hO hS aB hq qB henc (hb oAdv) _ s₀ h0 (outAdv, s₁) hs₁
  have h2 := Comp.fits_eval hO hS aB hq R.finish _ (.cons s₁ (.cons outAdv .nil))
    (Env.fits_pair h1 (hA outAdv)) y hy
  refine Ty.fits_mono ?_ _ _ h2
  have hle := Nat.mul_le_mul_left qAdv
    (le_trans (Nat.le_add_right R.handle.cost C.codecCost) (le_max_right I.uCost _))
  have e1 : qAdv * (qB + R.handle.cost + R.handle.nq * aB) =
      qAdv * qB + qAdv * R.handle.cost + qAdv * R.handle.nq * aB := by ring
  have e2 : (R.init.nq + qAdv * R.handle.nq + R.finish.nq) * aB =
      R.init.nq * aB + qAdv * R.handle.nq * aB + R.finish.nq * aB := by ring
  dsimp only [CostedReduction.totalCost, CostedReduction.nq,
    CostedReduction.totalQueries, Comp.nq] at e1 e2 ⊢
  omega

/-- Every `.inr t` game query along every reachable branch of `oa` satisfies `qPred t`. -/
@[expose] def AllGameQueries {κ : Type} {G : OracleSpec κ} (qPred : κ → Prop) :
    {α : Type} → OracleComp (unifSpec + G) α → Prop :=
  OracleComp.construct (C := fun _ => Prop)
    (fun _ => True)
    (fun q _ r => (match q with | .inl _ => True | .inr t => qPred t) ∧ ∀ u, r u)

end Reductions

/-! ## Cost-independent leaf block width -/

section BaseFits

theorem Ty.baseFits_mono {W W' : ℕ} (h : W ≤ W') :
    ∀ (t : Ty S) (x : t.denote), t.BaseFits W x → t.BaseFits W' x
  | .base _, _, hx => by simp only [Ty.BaseFits] at hx ⊢; omega
  | .unit, _, _ | .bool, _, _ | .nat, _, _ | .opt _, none, _ => trivial
  | .opt t, some a, hx | .sum t _, .inl a, hx => Ty.baseFits_mono h t a hx
  | .sum _ u, .inr b, hx => Ty.baseFits_mono h u b hx
  | .prod t u, _, hx => ⟨Ty.baseFits_mono h t _ hx.1, Ty.baseFits_mono h u _ hx.2⟩
  | .list t, _, hx => fun x hm => Ty.baseFits_mono h t x (hx x hm)
  | .tbl t, _, hx => fun i => Ty.baseFits_mono h t _ (hx i)

@[expose] def Env.BaseFits (W : ℕ) : {Γ : List (Ty S)} → Env Γ → Prop
  | _, .nil => True
  | _, .cons (t := t) x ρ => t.BaseFits W x ∧ Env.BaseFits W ρ

theorem Env.baseFits_get {W : ℕ} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (ρ : Env Γ) (v : Var Γ t),
      Env.BaseFits W ρ → t.BaseFits W (ρ.get v)
  | _, _, .cons _ _, .zero, hρ => hρ.1
  | _, _, .cons _ ρ, .succ v, hρ => Env.baseFits_get ρ v hρ.2

theorem OpsBaseBounded.sum {O₁ O₂ : Ops S} {W₁ W₂ : ℕ}
    (h₁ : OpsBaseBounded O₁ W₁) (h₂ : OpsBaseBounded O₂ W₂) :
    OpsBaseBounded (O₁.sum O₂) (max W₁ W₂)
  | .inl o, x, W, hx => Ty.baseFits_mono (by omega) _ _ (h₁ o x W hx)
  | .inr o, x, W, hx => Ty.baseFits_mono (by omega) _ _ (h₂ o x W hx)

end BaseFits

end ReductionDsl
