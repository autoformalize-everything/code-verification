/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.ReductionDsl.Core
public import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Session.ACD19.Ratchet.LibsignalBound

/-!
# Variable Renaming, Auxiliary Context Maps, and Length-Guarded Wrappers for `ReductionDsl`

Provides variable renaming (`Expr.renameM`, `Comp.renameM`), weakening helpers (`wk1`/`wk2`,
`wkClosed`, `wkTop1..3`), auxiliary-rooted sort/environment maps (`mapTy`, `toVal`, `mapCtx`,
`mapEnvAux`, `callMacroAux`), and length-guarded reduction wrappers (`guardRed`, `guardTwoStageRed`,
`gTwoStageBounded_of_bounds`).
-/

public section

set_option autoImplicit false

/-! ## Variable renaming on `Expr` and `Comp` -/

namespace ReductionDsl

open OracleSpec OracleComp

@[expose] def liftRen {S : Sig} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {a : Ty S} :
    ∀ ⦃u⦄, Var (a :: Γ) u → Var (a :: Δ) u
  | _, .zero => .zero
  | _, .succ v => .succ (ξ v)

theorem get_liftRen {S : Sig} {Γ Δ : List (Ty S)} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u}
    {ρ₁ : Env Γ} {ρ₂ : Env Δ} (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v)
    {a : Ty S} (x : a.denote) ⦃u : Ty S⦄ (v : Var (a :: Γ) u) :
    (Env.cons x ρ₂).get (liftRen ξ v) = (Env.cons x ρ₁).get v := by
  cases v with | zero => rfl | succ v => exact hξ v

@[expose] def Expr.renameM {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} : Expr O Γ t → Expr O Δ t
  | .var v => .var (ξ v)
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .add a b => .add (Expr.renameM ξ a) (Expr.renameM ξ b)
  | .sub a b => .sub (Expr.renameM ξ a) (Expr.renameM ξ b)
  | .mulK k a => .mulK k (Expr.renameM ξ a)
  | .divK k a => .divK k (Expr.renameM ξ a)
  | .modK k a => .modK k (Expr.renameM ξ a)
  | .lt a b => .lt (Expr.renameM ξ a) (Expr.renameM ξ b)
  | .eqN a b => .eqN (Expr.renameM ξ a) (Expr.renameM ξ b)
  | .not a => .not (Expr.renameM ξ a)
  | .and a b => .and (Expr.renameM ξ a) (Expr.renameM ξ b)
  | .ite c a b => .ite (Expr.renameM ξ c) (Expr.renameM ξ a) (Expr.renameM ξ b)
  | .pair a b => .pair (Expr.renameM ξ a) (Expr.renameM ξ b)
  | .fst a => .fst (Expr.renameM ξ a)
  | .snd a => .snd (Expr.renameM ξ a)
  | .inl a => .inl (Expr.renameM ξ a)
  | .inr a => .inr (Expr.renameM ξ a)
  | .none => .none
  | .some a => .some (Expr.renameM ξ a)
  | .caseOpt e n s =>
    .caseOpt (Expr.renameM ξ e) (Expr.renameM ξ n) (Expr.renameM (liftRen ξ) s)
  | .caseSum e l r =>
    .caseSum (Expr.renameM ξ e) (Expr.renameM (liftRen ξ) l) (Expr.renameM (liftRen ξ) r)
  | .letE e b => .letE (Expr.renameM ξ e) (Expr.renameM (liftRen ξ) b)
  | .op o a => .op o (Expr.renameM ξ a)
  | .nil => .nil
  | .cons x l => .cons (Expr.renameM ξ x) (Expr.renameM ξ l)
  | .len l => .len (Expr.renameM ξ l)
  | .take n l => .take (Expr.renameM ξ n) (Expr.renameM ξ l)
  | .appendL K a b => .appendL K (Expr.renameM ξ a) (Expr.renameM ξ b)
  | .findB K l p => .findB K (Expr.renameM ξ l) (Expr.renameM (liftRen ξ) p)
  | .anyB K l p => .anyB K (Expr.renameM ξ l) (Expr.renameM (liftRen ξ) p)
  | .mapB K l f => .mapB K (Expr.renameM ξ l) (Expr.renameM (liftRen ξ) f)
  | .foldrB K l z f =>
    .foldrB K (Expr.renameM ξ l) (Expr.renameM ξ z) (Expr.renameM (liftRen (liftRen ξ)) f)
  | .tconst a => .tconst (Expr.renameM ξ a)
  | .tget m i => .tget (Expr.renameM ξ m) (Expr.renameM ξ i)
  | .tset m i a => .tset (Expr.renameM ξ m) (Expr.renameM ξ i) (Expr.renameM ξ a)

@[simp] theorem Expr.renameM_cost {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    (Expr.renameM ξ e).cost = e.cost := by
  induction e generalizing Δ <;> simp only [Expr.renameM, Expr.cost, *]

@[simp] theorem Expr.renameM_size {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    (Expr.renameM ξ e).size = e.size := by
  induction e generalizing Δ <;> simp only [Expr.renameM, Expr.size, *]

/-- Bit-length-independent AST node count (every constructor and literal counts `1`). -/
@[expose, simp] def Expr.nodes {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 1
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .cons a b | _, _, .take a b
  | _, _, .letE a b | _, _, .appendL _ a b | _, _, .findB _ a b
  | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b => a.nodes + b.nodes + 1
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .op _ a => a.nodes + 1
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b
  | _, _, .foldrB _ c a b | _, _, .tset c a b => c.nodes + a.nodes + b.nodes + 1

@[simp] theorem Expr.renameM_nodes {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    (Expr.renameM ξ e).nodes = e.nodes := by
  induction e generalizing Δ <;> simp only [Expr.renameM, Expr.nodes, *]

theorem Expr.renameM_eval {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S} (e : Expr O Γ t)
    {ρ₁ : Env Γ} {ρ₂ : Env Δ} (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) :
    (Expr.renameM ξ e).eval ρ₂ = e.eval ρ₁ := by
  induction e generalizing Δ with
  | var v => exact hξ v
  | unit | bool _ | nat _ | none | nil => rfl
  | caseOpt e _ _ ihe ihn ihs =>
    simp only [Expr.renameM, Expr.eval, ihe hξ]
    cases e.eval ρ₁ with | none => exact ihn hξ | some x => exact ihs (get_liftRen hξ x)
  | caseSum e _ _ ihe ihl ihr =>
    simp only [Expr.renameM, Expr.eval, ihe hξ]
    cases e.eval ρ₁ with
    | inl x => exact ihl (get_liftRen hξ x)
    | inr y => exact ihr (get_liftRen hξ y)
  | letE e _ ihe ihb =>
    simp only [Expr.renameM, Expr.eval, ihe hξ]; exact ihb (get_liftRen hξ (e.eval ρ₁))
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
    simp only [Expr.renameM, Expr.eval, ihl hξ]; congr 1; funext x; exact ihp (get_liftRen hξ x)
  | foldrB _ _ _ _ ihl ihz ihf =>
    simp only [Expr.renameM, Expr.eval, ihl hξ, ihz hξ]
    congr 1; funext x acc; exact ihf (get_liftRen (get_liftRen hξ acc) x)
  | tget _ _ ih1 ih2 => simp [Expr.renameM, Expr.eval, ih1 hξ, ih2 hξ]
  | tset _ _ _ ih1 ih2 ih3 => simp only [Expr.renameM, Expr.eval, ih1 hξ, ih2 hξ, ih3 hξ]
  | _ => simp only [Expr.renameM, Expr.eval]; grind

@[expose] def Comp.renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} :
    Comp O I Γ t → Comp O I Δ t
  | .ret e => .ret (Expr.renameM ξ e)
  | .bind c k => .bind (Comp.renameM ξ c) (Comp.renameM (liftRen ξ) k)
  | .ite b c d => .ite (Expr.renameM ξ b) (Comp.renameM ξ c) (Comp.renameM ξ d)
  | .caseOpt e n s =>
    .caseOpt (Expr.renameM ξ e) (Comp.renameM ξ n) (Comp.renameM (liftRen ξ) s)
  | .caseSum e l r =>
    .caseSum (Expr.renameM ξ e) (Comp.renameM (liftRen ξ) l) (Comp.renameM (liftRen ξ) r)
  | .sample s e => .sample s (Expr.renameM ξ e)
  | .query g e => .query g (Expr.renameM ξ e)
  | .iter n e body => .iter n (Expr.renameM ξ e) (Comp.renameM (liftRen ξ) body)
  | .findM K l p => .findM K (Expr.renameM ξ l) (Comp.renameM (liftRen ξ) p)
  | .anyM K l p => .anyM K (Expr.renameM ξ l) (Comp.renameM (liftRen ξ) p)
  | .mapM K l f => .mapM K (Expr.renameM ξ l) (Comp.renameM (liftRen ξ) f)
  | .consumeFirstM K l p mk =>
    .consumeFirstM K (Expr.renameM ξ l) (Comp.renameM (liftRen ξ) p) (Expr.renameM (liftRen ξ) mk)
  | .foldM K l z f =>
    .foldM K (Expr.renameM ξ l) (Expr.renameM ξ z) (Comp.renameM (liftRen (liftRen ξ)) f)

@[simp] theorem Comp.renameM_cost {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S}
    (c : Comp O I Γ t) : (Comp.renameM ξ c).cost = c.cost := by
  induction c generalizing Δ <;> simp only [Comp.renameM, Comp.cost, Expr.renameM_cost, *]

@[simp] theorem Comp.renameM_size {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S}
    (c : Comp O I Γ t) : (Comp.renameM ξ c).size = c.size := by
  induction c generalizing Δ <;> simp only [Comp.renameM, Comp.size, Expr.renameM_size, *]

@[expose, simp] def Comp.nodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => e.nodes + 1
  | _, _, .bind c k => c.nodes + k.nodes + 1
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    b.nodes + c.nodes + d.nodes + 1
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
    e.nodes + body.nodes + 1
  | _, _, .consumeFirstM _ l p mk => l.nodes + p.nodes + mk.nodes + 1
  | _, _, .foldM _ l z f => l.nodes + z.nodes + f.nodes + 1

@[simp] theorem Comp.renameM_nodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S}
    (c : Comp O I Γ t) : (Comp.renameM ξ c).nodes = c.nodes := by
  induction c generalizing Δ <;> simp only [Comp.renameM, Comp.nodes, Expr.renameM_nodes, *]

@[expose, simp] def CostedReduction.nodes {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ}
    {C : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G C rIn aIn aOut out) : ℕ :=
  R.init.nodes + R.handle.nodes + R.finish.nodes

@[simp] theorem Comp.renameM_queries {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S}
    (c : Comp O I Γ t) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (Comp.renameM ξ c).queries w ws = c.queries w ws := by
  induction c generalizing Δ <;> simp only [Comp.renameM, Comp.queries, *]

private theorem iterM_congr {m : Type → Type} [Monad m] {α : Type}
    {f g : α → m α} (h : ∀ a, f a = g a) : ∀ (n : ℕ) (a : α), iterM f n a = iterM g n a
  | 0, _ => rfl
  | n + 1, a => by simp only [iterM, h a]; exact bind_congr fun b => iterM_congr h n b

private theorem findML_congr {m : Type → Type} [Monad m] {α : Type}
    {p q : α → m Bool} (h : ∀ x, p x = q x) : ∀ xs : List α, findML p xs = findML q xs
  | [] => rfl
  | x :: xs => by simp only [findML, h x, findML_congr h xs]

private theorem anyML_congr {m : Type → Type} [Monad m] {α : Type}
    {p q : α → m Bool} (h : ∀ x, p x = q x) : ∀ xs : List α, anyML p xs = anyML q xs
  | [] => rfl
  | x :: xs => by simp only [anyML, h x, anyML_congr h xs]

private theorem mapML_congr {m : Type → Type} [Monad m] {α β : Type}
    {f g : α → m β} (h : ∀ x, f x = g x) : ∀ xs : List α, mapML f xs = mapML g xs
  | [] => rfl
  | x :: xs => by simp only [mapML, h x, mapML_congr h xs]

private theorem consumeFirstML_congr {m : Type → Type} [Monad m] {α : Type}
    {p q : α → m Bool} {mk₁ mk₂ : α → α} (hp : ∀ x, p x = q x) (hm : ∀ x, mk₁ x = mk₂ x) :
    ∀ xs : List α, consumeFirstML p mk₁ xs = consumeFirstML q mk₂ xs
  | [] => rfl
  | x :: xs => by simp only [consumeFirstML, hp x, hm x, consumeFirstML_congr hp hm xs]

private theorem foldML_congr {m : Type → Type} [Monad m] {α β : Type}
    {f g : α → β → m β} (h : ∀ x b, f x b = g x b) :
    ∀ (b : β) (xs : List α), foldML f b xs = foldML g b xs
  | _, [] => rfl
  | b, x :: xs => by simp only [foldML, h x b]; exact bind_congr fun b' => foldML_congr h b' xs

theorem Comp.renameM_eval {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u}
    {t : Ty S} (c : Comp O I Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) :
    (Comp.renameM ξ c).eval ρ₂ = c.eval ρ₁ := by
  induction c generalizing Δ with
  | ret e => simp [Comp.renameM, Comp.eval, Expr.renameM_eval e hξ]
  | bind _ _ ihc ihk => simp only [Comp.renameM, Comp.eval, ihc hξ]; exact bind_congr fun x => ihk (get_liftRen hξ x)
  | ite b _ _ ihc ihd => simp only [Comp.renameM, Comp.eval, Expr.renameM_eval b hξ]; split_ifs <;> [exact ihc hξ; exact ihd hξ]
  | caseOpt e _ _ ihn ihs =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with | none => exact ihn hξ | some x => exact ihs (get_liftRen hξ x)
  | caseSum e _ _ ihl ihr =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with | inl x => exact ihl (get_liftRen hξ x) | inr y => exact ihr (get_liftRen hξ y)
  | sample _ e | query _ e => simp only [Comp.renameM, Comp.eval]; rw [Expr.renameM_eval e hξ]
  | iter n e _ ihb =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval e hξ]
    exact iterM_congr (fun a => ihb (get_liftRen hξ a)) n (e.eval ρ₁)
  | findM _ l _ ihp =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval l hξ]
    exact findML_congr (fun x => ihp (get_liftRen hξ x)) _
  | anyM _ l _ ihp =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval l hξ]
    exact anyML_congr (fun x => ihp (get_liftRen hξ x)) _
  | mapM _ l _ ihf =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval l hξ]
    exact mapML_congr (fun x => ihf (get_liftRen hξ x)) _
  | consumeFirstM _ l _ mk ihp =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval l hξ]
    exact consumeFirstML_congr (fun x => ihp (get_liftRen hξ x))
      (fun x => Expr.renameM_eval mk (get_liftRen hξ x)) _
  | foldM _ l z _ ihf =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ]
    exact foldML_congr (fun x acc => ihf (get_liftRen (get_liftRen hξ acc) x)) _ _

@[expose, reducible] def Comp.wk1 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {a t : Ty S} (c : Comp O I Γ t) : Comp O I (a :: Γ) t :=
  Comp.renameM (fun ⦃_⦄ v => .succ v) c

@[expose, reducible] def Comp.wk2 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {a b t : Ty S} (c : Comp O I Γ t) : Comp O I (a :: b :: Γ) t :=
  Comp.renameM (fun ⦃_⦄ v => .succ (.succ v)) c

theorem Comp.wk1_eval {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {a t : Ty S} (c : Comp O I Γ t) (x : a.denote) (ρ : Env Γ) :
    (Comp.wk1 c).eval (.cons x ρ) = c.eval ρ :=
  Comp.renameM_eval c (fun ⦃_⦄ _ => rfl)

@[expose, reducible] def Expr.wkClosed {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O [] t) : Expr O Γ t :=
  Expr.renameM (fun ⦃_⦄ v => by cases v) e

@[expose, reducible] def Expr.wkTop1 {S : Sig} {O : Ops S} {Γ : List (Ty S)} {a t : Ty S}
    (e : Expr O [a] t) : Expr O (a :: Γ) t :=
  Expr.renameM (fun ⦃_⦄ v => match v with | .zero => .zero | .succ w => nomatch w) e

theorem Expr.wkTop1_eval {S : Sig} {O : Ops S} {Γ : List (Ty S)} {a t : Ty S}
    (e : Expr O [a] t) (x : a.denote) (ρ : Env Γ) :
    (Expr.wkTop1 e).eval (.cons x ρ) = e.eval (.cons x .nil) :=
  Expr.renameM_eval e fun ⦃_⦄ v => by cases v with | zero => rfl | succ w => nomatch w

@[expose, reducible] def Comp.wkTop2 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {a b t : Ty S} (c : Comp O I [a, b] t) : Comp O I (a :: b :: Γ) t :=
  Comp.renameM
    (fun ⦃_⦄ v => match v with | .zero => .zero | .succ .zero => .succ .zero | .succ (.succ w) => nomatch w) c

theorem Comp.wkTop2_eval {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {a b t : Ty S} (c : Comp O I [a, b] t)
    (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    (Comp.wkTop2 c).eval (.cons x (.cons y ρ)) = c.eval (.cons x (.cons y .nil)) :=
  Comp.renameM_eval c fun ⦃_⦄ v => by
    cases v with | zero => rfl | succ w => cases w with | zero => rfl | succ u => nomatch u

@[expose, reducible] def Comp.wkTop3 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {a b d t : Ty S} (c : Comp O I [a, b, d] t) : Comp O I (a :: b :: d :: Γ) t :=
  Comp.renameM
    (fun ⦃_⦄ v => match v with
      | .zero => .zero | .succ .zero => .succ .zero | .succ (.succ .zero) => .succ (.succ .zero)
      | .succ (.succ (.succ w)) => nomatch w) c

theorem Comp.wkTop3_eval {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {a b d t : Ty S} (c : Comp O I [a, b, d] t)
    (x : a.denote) (y : b.denote) (z : d.denote) (ρ : Env Γ) :
    (Comp.wkTop3 c).eval (.cons x (.cons y (.cons z ρ))) =
      c.eval (.cons x (.cons y (.cons z .nil))) :=
  Comp.renameM_eval c fun ⦃_⦄ v => by
    cases v with
    | zero => rfl
    | succ w => cases w with
      | zero => rfl
      | succ u => cases u with | zero => rfl | succ q => nomatch q

end ReductionDsl

namespace Computational.Proofs.ReductionDsl.MacroLift

open OracleSpec OracleComp
open _root_.ReductionDsl
open _root_.CryptoVerification.LibsignalSession (GRedBounded GTwoStageBounded evalTwoStage1)
open _root_.CryptoVerification.E2E.Costed (gRedBounded_of_bounds)

/-! ## Sort-to-type substitution and auxiliary-rooted environments -/

section Subst

@[expose, reducible] def mapTy {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) : Ty S₁ → Ty S₂
  | .base b => f b
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat
  | .opt t => .opt (mapTy f t)
  | .prod t u => .prod (mapTy f t) (mapTy f u)
  | .sum t u => .sum (mapTy f t) (mapTy f u)
  | .list t => .list (mapTy f t)
  | .tbl t => .tbl (mapTy f t)

@[expose] def toVal {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂)
    (toDen : (b : S₁.Base) → S₁.den b → (f b).denote) :
    (t : Ty S₁) → t.denote → (mapTy f t).denote
  | .base b, x => toDen b x
  | .unit, x | .bool, x | .nat, x => x
  | .opt t, x => x.map (toVal f toDen t)
  | .prod t u, x => (toVal f toDen t x.1, toVal f toDen u x.2)
  | .sum t u, x => Sum.map (toVal f toDen t) (toVal f toDen u) x
  | .list t, x => x.map (toVal f toDen t)
  | .tbl t, m => fun i => toVal f toDen t (m i)

/-- Translated context `Γ.map (mapTy f) ++ [auxT]`, definitionally commuting with `cons`. -/
@[expose, reducible] def mapCtx {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂) :
    List (Ty S₁) → List (Ty S₂)
  | [] => [auxT]
  | t :: Γ => mapTy f t :: mapCtx f auxT Γ

@[expose] def mapVarAux {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂) :
    {Γ : List (Ty S₁)} → {t : Ty S₁} → Var Γ t → Var (mapCtx f auxT Γ) (mapTy f t)
  | _, _, .zero => .zero
  | _, _, .succ v => .succ (mapVarAux f auxT v)

@[expose] def auxVar {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂) :
    (Γ : List (Ty S₁)) → Var (mapCtx f auxT Γ) auxT
  | [] => .zero
  | _ :: Γ => .succ (auxVar f auxT Γ)

@[expose] def mapEnvAux {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) {auxT : Ty S₂}
    (toDen : (b : S₁.Base) → S₁.den b → (f b).denote) (aux : auxT.denote) :
    {Γ : List (Ty S₁)} → Env Γ → Env (mapCtx f auxT Γ)
  | _, .nil => .cons aux .nil
  | _, .cons x ρ => .cons (toVal f toDen _ x) (mapEnvAux f toDen aux ρ)

theorem get_mapEnvAux {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) {auxT : Ty S₂}
    (toDen : (b : S₁.Base) → S₁.den b → (f b).denote) (aux : auxT.denote)
    {Γ : List (Ty S₁)} {t : Ty S₁} (ρ : Env Γ) (v : Var Γ t) :
    (mapEnvAux f toDen aux ρ).get (mapVarAux f auxT v) = toVal f toDen t (ρ.get v) := by
  induction v with
  | zero => cases ρ; rfl
  | succ _ ih => cases ρ with | cons _ ρ => exact ih ρ

theorem get_auxVar {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) {auxT : Ty S₂}
    (toDen : (b : S₁.Base) → S₁.den b → (f b).denote) (aux : auxT.denote) :
    ∀ {Γ : List (Ty S₁)} (ρ : Env Γ), (mapEnvAux f toDen aux ρ).get (auxVar f auxT Γ) = aux
  | _, .nil => rfl
  | _, .cons _ ρ => get_auxVar f toDen aux ρ

@[expose] def callMacroAux {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (Γ : List (Ty S₁)) {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι} {I₂ : Iface S₂ T}
    {a b : Ty S₂} (c : Comp O₂ I₂ [a, auxT] b) : Comp O₂ I₂ (a :: mapCtx f auxT Γ) b :=
  Comp.renameM (fun ⦃_⦄ v => match v with | .zero => .zero | .succ .zero => .succ (auxVar f auxT Γ)) c

@[simp] theorem callMacroAux_cost {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (Γ : List (Ty S₁)) {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι} {I₂ : Iface S₂ T}
    {a b : Ty S₂} (c : Comp O₂ I₂ [a, auxT] b) : (callMacroAux f auxT Γ c).cost = c.cost :=
  Comp.renameM_cost _ c

@[simp] theorem callMacroAux_size {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (Γ : List (Ty S₁)) {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι} {I₂ : Iface S₂ T}
    {a b : Ty S₂} (c : Comp O₂ I₂ [a, auxT] b) : (callMacroAux f auxT Γ c).size = c.size :=
  Comp.renameM_size _ c

@[simp] theorem callMacroAux_queries {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (Γ : List (Ty S₁)) {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι} {I₂ : Iface S₂ T}
    {a b : Ty S₂} (c : Comp O₂ I₂ [a, auxT] b) (w : I₂.Tag → ℕ) (ws : I₂.smp.Samp → ℕ) :
    (callMacroAux f auxT Γ c).queries w ws = c.queries w ws :=
  Comp.renameM_queries _ c w ws

theorem callMacroAux_eval {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) {auxT : Ty S₂}
    (toDen : (b : S₁.Base) → S₁.den b → (f b).denote) (aux : auxT.denote)
    {Γ : List (Ty S₁)} (ρ : Env Γ) {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι}
    {I₂ : Iface S₂ T} {a b : Ty S₂} (c : Comp O₂ I₂ [a, auxT] b) (x : a.denote) :
    (callMacroAux f auxT Γ c).eval (.cons x (mapEnvAux f toDen aux ρ)) =
      c.eval (.cons x (.cons aux .nil)) :=
  Comp.renameM_eval c fun _ v => by
    cases v with
    | zero => rfl
    | succ v => cases v with | zero => exact get_auxVar f toDen aux ρ | succ v => nomatch v

end Subst

/-! ## Length-guarded reduction wrappers -/

section GuardRed

variable {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
  {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

@[expose] def dummyRed (dfltAIn : Expr O [] aIn) (dfltR : Expr O [] C.R)
    (dfltOut : Expr O [] out) : CostedReduction O I G C rIn aIn aOut out where
  σ := .unit
  init := .ret (.pair (Expr.wkClosed dfltAIn) .unit)
  handle := .ret (.pair (Expr.wkClosed dfltR) .unit)
  finish := .ret (Expr.wkClosed dfltOut)

@[simp] theorem dummyRed_totalQueries (dfltAIn : Expr O [] aIn) (dfltR : Expr O [] C.R)
    (dfltOut : Expr O [] out) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (q : ℕ) :
    (dummyRed (I := I) (C := C) (rIn := rIn) (aOut := aOut) dfltAIn dfltR dfltOut).totalQueries
      w ws q = 0 := by
  simp [CostedReduction.totalQueries, dummyRed, Comp.queries]

private theorem dummyRed_totalCost (dfltAIn : Expr O [] aIn) (dfltR : Expr O [] C.R)
    (dfltOut : Expr O [] out) (q : ℕ) :
    (dummyRed (I := I) (C := C) (rIn := rIn) (aOut := aOut) dfltAIn dfltR dfltOut).totalCost q =
      (dfltAIn.cost + 3) + q * max I.uCost (dfltR.cost + 3 + C.codecCost) + (dfltOut.cost + 1) := by
  simp [CostedReduction.totalCost, dummyRed, Expr.wkClosed, Comp.cost, Expr.cost]

private theorem dummyRed_size (dfltAIn : Expr O [] aIn) (dfltR : Expr O [] C.R)
    (dfltOut : Expr O [] out) :
    (dummyRed (I := I) (C := C) (rIn := rIn) (aOut := aOut) dfltAIn dfltR dfltOut).size =
      (dfltAIn.size + 3) + (dfltR.size + 3) + (dfltOut.size + 1) := by
  simp [CostedReduction.size, dummyRed, Expr.wkClosed, Comp.size, Expr.size]

/-- Guard `realR` behind proposition `P` (`[Decidable P]`), falling back to `dummyRed` when `¬ P`. -/
@[expose] def guardRed (P : Prop) [Decidable P] (realR : CostedReduction O I G C rIn aIn aOut out)
    (dfltAIn : Expr O [] aIn) (dfltR : Expr O [] C.R) (dfltOut : Expr O [] out) :
    CostedReduction O I G C rIn aIn aOut out :=
  if P then realR else dummyRed dfltAIn dfltR dfltOut

@[simp] theorem guardRed_pos {P : Prop} [Decidable P] (hP : P)
    (realR : CostedReduction O I G C rIn aIn aOut out)
    (dfltAIn : Expr O [] aIn) (dfltR : Expr O [] C.R) (dfltOut : Expr O [] out) :
    guardRed P realR dfltAIn dfltR dfltOut = realR := by
  simp [guardRed, hP]

theorem guardRed_gRedBounded {P : Prop} [Decidable P]
    (realR : CostedReduction O I G C rIn aIn aOut out)
    (dfltAIn : Expr O [] aIn) (dfltR : Expr O [] C.R) (dfltOut : Expr O [] out)
    (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ) (q qOut costBudget : ℕ)
    (hCostPos : P → realR.totalCost q ≤ costBudget)
    (hCostNeg :
      (dfltAIn.cost + 3) + q * max I.uCost (dfltR.cost + 3 + C.codecCost) + (dfltOut.cost + 1) ≤
        costBudget)
    (hSizePos : P → realR.size ≤ reductionSizeBudget + 2 ^ 12 * ReductionDsl.bits costBudget)
    (hSizeNeg : (dfltAIn.size + 3) + (dfltR.size + 3) + (dfltOut.size + 1) ≤ reductionSizeBudget)
    (hQueriesPos : P → realR.totalQueries wTag wSamp q ≤ qOut)
    (hO : OpsSizeHonest O) (hS : SampSizeHonest I.smp)
    (hSig : SigIoCapSound S) (hNoTbl : OpsNoTbl O) (hIo : IoHonest O I C) :
    GRedBounded (guardRed P realR dfltAIn dfltR dfltOut) wTag wSamp q qOut costBudget := by
  unfold guardRed
  split_ifs with hP
  · exact gRedBounded_of_bounds realR wTag wSamp q qOut costBudget
      (hCostPos hP) (hSizePos hP) (hQueriesPos hP) hO hS hSig hNoTbl hIo
  · exact gRedBounded_of_bounds _ wTag wSamp q qOut costBudget
      (by rw [dummyRed_totalCost]; exact hCostNeg)
      (by rw [dummyRed_size]; exact Nat.le_trans hSizeNeg (Nat.le_add_right _ _))
      (by rw [dummyRed_totalQueries]; exact Nat.zero_le qOut) hO hS hSig hNoTbl hIo

/-- Construct `GTwoStageBounded` from static cost, AST size, query, and size-honesty bounds and the
table I/O-honesty hypotheses. -/
theorem gTwoStageBounded_of_bounds (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ) (q qOut costBudget : ℕ)
    (hCost : R.totalCost q ≤ costBudget)
    (hSize : R.size ≤ reductionSizeBudget + 2 ^ 12 * ReductionDsl.bits costBudget)
    (hQueries : R.totalQueries wTag wSamp q ≤ qOut)
    (hO : OpsSizeHonest O) (hS : SampSizeHonest I.smp)
    (hSig : SigIoCapSound S) (hNoTbl : OpsNoTbl O) (hIo : IoHonest O I C) :
    GTwoStageBounded R wTag wSamp q qOut costBudget := by
  refine ⟨hCost, hSize, hQueries,
    CryptoVerification.E2E.Costed.costedOpsSizeHonest_of_opsSizeHonest hO,
    CryptoVerification.E2E.Costed.costedSampSizeHonest_of_sampSizeHonest hS,
    hSig, hNoTbl, fun B => R.time_le_timeBudget_of_ioHonest hIo hCost _,
    fun B hA A hfit x hx dflt => ?_⟩
  refine R.runFits_of_bounds hCost hO hS
    (fun v => (CryptoVerification.E2E.Costed.costedFits_iff_fits B aOut v).1 (hA v)) hfit
    ((CryptoVerification.E2E.Costed.costedFits_iff_fits B rIn x).1 hx) dflt ?_
  have : 2 * costBudget * (B + 1) + 2 * (q + 1) * B + (2 * q * B + 4 * q + 2) =
      2 * (costBudget + 2 * q + 1) * (B + 1) := by ring
  omega

@[expose] def dummyTwoStageRed (dfltAIn : Expr O [] aIn) (dfltR : Expr O [] C.R)
    (dfltCh : Expr O [] ch) (dfltOut : Expr O [] out) :
    TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out where
  σ := .unit
  π := .unit
  init := .ret (.pair (Expr.wkClosed dfltAIn) .unit)
  handlePre := .ret (.inl (.pair (Expr.wkClosed dfltR) .unit))
  chDone := .ret (Expr.wkClosed dfltCh)
  resume := .ret (.pair (Expr.wkClosed dfltR) .unit)
  handlePost := .ret (.pair (Expr.wkClosed dfltR) .unit)
  finish := .ret (Expr.wkClosed dfltOut)

@[simp] theorem dummyTwoStageRed_totalQueries (dfltAIn : Expr O [] aIn) (dfltR : Expr O [] C.R)
    (dfltCh : Expr O [] ch) (dfltOut : Expr O [] out) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (q : ℕ) :
    (dummyTwoStageRed (I := I) (C := C) (rIn := rIn) (aOut := aOut) (rIn2 := rIn2)
      dfltAIn dfltR dfltCh dfltOut).totalQueries w ws q = 0 := by
  simp [TwoStageCostedReduction.totalQueries, dummyTwoStageRed, Comp.queries]

theorem dummyTwoStageRed_totalCost (dfltAIn : Expr O [] aIn) (dfltR : Expr O [] C.R)
    (dfltCh : Expr O [] ch) (dfltOut : Expr O [] out) (q : ℕ) :
    (dummyTwoStageRed (I := I) (C := C) (rIn := rIn) (aOut := aOut) (rIn2 := rIn2)
      dfltAIn dfltR dfltCh dfltOut).totalCost q =
      (dfltAIn.cost + 3) + q * max I.uCost (dfltR.cost + 4 + C.codecCost) +
        max (dfltCh.cost + 1) (dfltR.cost + 3) + (dfltOut.cost + 1) := by
  have hmax : max (dfltR.cost + 4) (dfltR.cost + 3) = dfltR.cost + 4 := by omega
  simp only [TwoStageCostedReduction.totalCost, dummyTwoStageRed, Expr.wkClosed, Comp.cost,
    Expr.cost, Expr.renameM_cost]
  rw [show dfltR.cost + 1 + 1 + 1 + 1 = dfltR.cost + 4 by omega,
    show dfltR.cost + 1 + 1 + 1 = dfltR.cost + 3 by omega, hmax]

theorem dummyTwoStageRed_size (dfltAIn : Expr O [] aIn) (dfltR : Expr O [] C.R)
    (dfltCh : Expr O [] ch) (dfltOut : Expr O [] out) :
    (dummyTwoStageRed (I := I) (C := C) (rIn := rIn) (aOut := aOut) (rIn2 := rIn2)
      dfltAIn dfltR dfltCh dfltOut).size =
      (dfltAIn.size + 3) + (dfltR.size + 4) + (dfltCh.size + 1) +
        (dfltR.size + 3) + (dfltR.size + 3) + (dfltOut.size + 1) := by
  simp [TwoStageCostedReduction.size, dummyTwoStageRed, Expr.wkClosed, Comp.size, Expr.size]

/-- Guard `realR` behind proposition `P` (`[Decidable P]`), falling back to `dummyTwoStageRed`
when `¬ P`. -/
@[expose] def guardTwoStageRed (P : Prop) [Decidable P]
    (realR : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (dfltAIn : Expr O [] aIn) (dfltR : Expr O [] C.R)
    (dfltCh : Expr O [] ch) (dfltOut : Expr O [] out) :
    TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out :=
  if P then realR else dummyTwoStageRed dfltAIn dfltR dfltCh dfltOut

@[simp] theorem guardTwoStageRed_pos {P : Prop} [Decidable P] (hP : P)
    (realR : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (dfltAIn : Expr O [] aIn) (dfltR : Expr O [] C.R)
    (dfltCh : Expr O [] ch) (dfltOut : Expr O [] out) :
    guardTwoStageRed P realR dfltAIn dfltR dfltCh dfltOut = realR := by
  simp [guardTwoStageRed, hP]

end GuardRed

end Computational.Proofs.ReductionDsl.MacroLift
