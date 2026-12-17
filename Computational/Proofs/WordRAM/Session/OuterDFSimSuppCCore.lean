/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuery -- proof-setup: allow-public-import OpQTbl appears in exported signatures

/-!
# `SuppE`/`SuppC` core (`OuterDFSimSuppCCore`, #22)

Untrusted, proofs only. Structural over-approximations `SuppE`/`SuppC` with tabled-op-free
evaluation and renaming lemmas; the `gsupp` bridge lives in `OuterDFSimSuppC`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var get_liftRen liftRen)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed guardQ liftE qFree)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore

section SuppEngine

variable {S₀ : Sig} {O : Ops S₀} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}

/-- Post-op output relation for a tabled or untabled operation `o` under `tbl`. -/
@[expose] def OpPostVal (tbl : OpQTbl O T') (o : O.Op) (v : (O.cod o).denote) : Prop :=
  if h : (tbl o).isSome then
    ∃ (x : (O.dom o).denote) (r : ((tbl o).get h).raw.denote),
      v = ((tbl o).get h).post.eval (.cons r (.cons x .nil))
  else True

/-- Structural relational over-approximation of `gsupp _ _ (wireEval (liftE _ _ tbl _ e) ρ)`. -/
@[expose] def SuppE (tbl : OpQTbl O T') :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Env Γ → t.denote → Prop
  | _, _, .var x, ρ, v => v = ρ.get x
  | _, _, .pair a b, ρ, v => ∃ va vb, SuppE tbl a ρ va ∧ SuppE tbl b ρ vb ∧ v = (va, vb)
  | _, _, .fst a, ρ, v => ∃ va, SuppE tbl a ρ va ∧ v = va.1
  | _, _, .snd a, ρ, v => ∃ va, SuppE tbl a ρ va ∧ v = va.2
  | _, _, .inl a, ρ, v => ∃ va, SuppE tbl a ρ va ∧ v = .inl va
  | _, _, .inr a, ρ, v => ∃ va, SuppE tbl a ρ va ∧ v = .inr va
  | _, _, .none, _, v => v = none
  | _, _, .some a, ρ, v => ∃ va, SuppE tbl a ρ va ∧ v = some va
  | _, _, .letE a b, ρ, v => ∃ va, SuppE tbl a ρ va ∧ SuppE tbl b (.cons va ρ) v
  | _, _, .ite c a b, ρ, v =>
      ∃ vc, SuppE tbl c ρ vc ∧ (if vc then SuppE tbl a ρ v else SuppE tbl b ρ v)
  | _, _, .caseOpt e n s, ρ, v =>
      ∃ ve, SuppE tbl e ρ ve ∧
        match ve with | none => SuppE tbl n ρ v | some x => SuppE tbl s (.cons x ρ) v
  | _, _, .caseSum e l r, ρ, v =>
      ∃ ve, SuppE tbl e ρ ve ∧
        match ve with | .inl x => SuppE tbl l (.cons x ρ) v | .inr y => SuppE tbl r (.cons y ρ) v
  | _, _, .appendL K a b, ρ, v =>
      ∃ va vb, SuppE tbl a ρ va ∧ SuppE tbl b ρ vb ∧ v = (va ++ vb).take K
  | _, _, .op o a, ρ, v =>
      if qFree tbl (.op o a) then v = (Expr.op o a).eval ρ else OpPostVal tbl o v
  | _, _, e, ρ, v => if qFree tbl e then v = e.eval ρ else True

/-- Structural relational over-approximation of `gsupp _ _ (wireEval (liftC _ _ tbl _ c) ρ)`. -/
@[expose] def SuppC {I : Iface S₀ T} (tbl : OpQTbl O T') :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Env Γ → t.denote → Prop
  | _, _, .ret e, ρ, v => SuppE tbl e ρ v
  | _, _, .bind c k, ρ, v => ∃ vc, SuppC tbl c ρ vc ∧ SuppC tbl k (.cons vc ρ) v
  | _, _, .ite b c d, ρ, v =>
      ∃ vb, SuppE tbl b ρ vb ∧ (if vb then SuppC tbl c ρ v else SuppC tbl d ρ v)
  | _, _, .caseOpt e n s, ρ, v =>
      ∃ ve, SuppE tbl e ρ ve ∧
        match ve with | none => SuppC tbl n ρ v | some x => SuppC tbl s (.cons x ρ) v
  | _, _, .caseSum e l r, ρ, v =>
      ∃ ve, SuppE tbl e ρ ve ∧
        match ve with | .inl x => SuppC tbl l (.cons x ρ) v | .inr y => SuppC tbl r (.cons y ρ) v
  | _, _, _, _, _ => True

theorem liftE_of_qFree' (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {Γ t} (e : Expr O Γ t) (h : qFree tbl e = true) :
    liftE I E tbl stbl e = .ret e := by
  cases e with
  | op o _ =>
      have ho : (tbl o).isSome = false := by
        dsimp only [qFree] at h; cases h0 : (tbl o).isSome <;> simp_all
      simp [liftE, ho, guardQ, h]
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | _ => simp [liftE, guardQ, h]

theorem suppE_eval_of_qFree (tbl : OpQTbl O T') {Γ t} (e : Expr O Γ t) (ρ : Env Γ)
    (h : qFree tbl e = true) : SuppE tbl e ρ (e.eval ρ) := by
  induction e with
  | var _ | none => rfl
  | pair a b i1 i2 | appendL _ a b i1 i2 =>
      simp only [qFree, Bool.and_eq_true] at h; exact ⟨_, _, i1 ρ h.1, i2 ρ h.2, rfl⟩
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih => exact ⟨_, ih ρ h, rfl⟩
  | letE _ _ i1 i2 =>
      simp only [qFree, Bool.and_eq_true] at h; exact ⟨_, i1 ρ h.1, i2 _ h.2⟩
  | ite c _ _ i1 i2 i3 =>
      simp only [qFree, Bool.and_eq_true] at h; refine ⟨c.eval ρ, i1 ρ h.1.1, ?_⟩
      dsimp only [Expr.eval]; split_ifs <;> [exact i2 ρ h.1.2; exact i3 ρ h.2]
  | caseOpt e _ _ i1 i2 i3 =>
      simp only [qFree, Bool.and_eq_true] at h; refine ⟨e.eval ρ, i1 ρ h.1.1, ?_⟩
      dsimp only [Expr.eval]; cases e.eval ρ <;> [exact i2 ρ h.1.2; exact i3 _ h.2]
  | caseSum e _ _ i1 i2 i3 =>
      simp only [qFree, Bool.and_eq_true] at h; refine ⟨e.eval ρ, i1 ρ h.1.1, ?_⟩
      dsimp only [Expr.eval]; cases e.eval ρ <;> [exact i2 _ h.1.2; exact i3 _ h.2]
  | _ => simp [SuppE, h]

/-- On a tabled-op-free expression `SuppE` is exact. -/
theorem suppE_eq_eval_of_qFree (tbl : OpQTbl O T') {Γ t} (e : Expr O Γ t) (ρ : Env Γ)
    {v : t.denote} (h : qFree tbl e = true) (hv : SuppE tbl e ρ v) : v = e.eval ρ := by
  induction e with
  | var _ | none => exact hv
  | unit => rfl
  | pair _ _ i1 i2 | appendL _ _ _ i1 i2 =>
      obtain ⟨_, _, h1, h2, rfl⟩ := hv; simp only [qFree, Bool.and_eq_true] at h
      rw [i1 ρ h.1 h1, i2 ρ h.2 h2]; rfl
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih =>
      obtain ⟨_, h1, rfl⟩ := hv; rw [ih ρ h h1]; rfl
  | letE _ _ i1 i2 =>
      obtain ⟨_, h1, h2⟩ := hv; simp only [qFree, Bool.and_eq_true] at h
      rw [i1 ρ h.1 h1] at h2; exact i2 _ h.2 h2
  | ite _ _ _ i1 i2 i3 =>
      obtain ⟨_, h1, hbr⟩ := hv; simp only [qFree, Bool.and_eq_true] at h
      rw [i1 ρ h.1.1 h1] at hbr; dsimp only [Expr.eval]
      split_ifs at hbr ⊢ <;> [exact i2 ρ h.1.2 hbr; exact i3 ρ h.2 hbr]
  | caseOpt e _ _ i1 i2 i3 =>
      obtain ⟨_, h1, hbr⟩ := hv; simp only [qFree, Bool.and_eq_true] at h
      rw [i1 ρ h.1.1 h1] at hbr; dsimp only [Expr.eval]
      cases hOpt : e.eval ρ <;> rw [hOpt] at hbr <;> [exact i2 ρ h.1.2 hbr; exact i3 _ h.2 hbr]
  | caseSum e _ _ i1 i2 i3 =>
      obtain ⟨_, h1, hbr⟩ := hv; simp only [qFree, Bool.and_eq_true] at h
      rw [i1 ρ h.1.1 h1] at hbr; dsimp only [Expr.eval]
      cases hSum : e.eval ρ <;> rw [hSum] at hbr <;> [exact i2 _ h.1.2 hbr; exact i3 _ h.2 hbr]
  | _ => simp only [SuppE, h, ↓reduceIte] at hv; exact hv

theorem qFree_renameM' (tbl : OpQTbl O T') {Γ Δ t} (e : Expr O Γ t)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) : qFree tbl (e.renameM ξ) = qFree tbl e := by
  induction e generalizing Δ <;> simp_all [Expr.renameM, qFree]

private theorem suppE_default_renameM (tbl : OpQTbl O T') {Γ Δ t} (e : Expr O Γ t)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ)
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) {v : t.denote}
    (hv : if qFree tbl (e.renameM ξ) then v = (e.renameM ξ).eval ρ' else True) :
    if qFree tbl e then v = e.eval ρ else True := by
  rwa [qFree_renameM', Expr.renameM_eval e hξ] at hv

/-- `SuppE` transports backwards along a variable renaming. -/
theorem suppE_of_renameM (tbl : OpQTbl O T') {Γ Δ t} (e : Expr O Γ t)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ)
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) {v : t.denote}
    (hv : SuppE tbl (e.renameM ξ) ρ' v) : SuppE tbl e ρ v := by
  induction e generalizing Δ with
  | var _ => simp only [Expr.renameM, SuppE] at hv ⊢; rw [hv, hξ]
  | none => exact hv
  | pair _ _ i1 i2 | appendL _ _ _ i1 i2 =>
      obtain ⟨_, _, h1, h2, rfl⟩ := hv; exact ⟨_, _, i1 ξ ρ ρ' hξ h1, i2 ξ ρ ρ' hξ h2, rfl⟩
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih =>
      obtain ⟨_, h1, rfl⟩ := hv; exact ⟨_, ih ξ ρ ρ' hξ h1, rfl⟩
  | letE _ _ i1 i2 =>
      obtain ⟨_, h1, h2⟩ := hv
      exact ⟨_, i1 ξ ρ ρ' hξ h1, i2 (liftRen ξ) _ _ (get_liftRen hξ _) h2⟩
  | ite _ _ _ i1 i2 i3 =>
      obtain ⟨vc, h1, h2⟩ := hv; refine ⟨vc, i1 ξ ρ ρ' hξ h1, ?_⟩
      cases vc <;> [exact i3 ξ ρ ρ' hξ h2; exact i2 ξ ρ ρ' hξ h2]
  | caseOpt _ _ _ i1 i2 i3 =>
      obtain ⟨ve, h1, h2⟩ := hv; refine ⟨ve, i1 ξ ρ ρ' hξ h1, ?_⟩
      cases ve <;> [exact i2 ξ ρ ρ' hξ h2; exact i3 (liftRen ξ) _ _ (get_liftRen hξ _) h2]
  | caseSum _ _ _ i1 i2 i3 =>
      obtain ⟨ve, h1, h2⟩ := hv; refine ⟨ve, i1 ξ ρ ρ' hξ h1, ?_⟩
      cases ve <;> [exact i2 (liftRen ξ) _ _ (get_liftRen hξ _) h2;
                    exact i3 (liftRen ξ) _ _ (get_liftRen hξ _) h2]
  | op o a _ =>
      have hq := qFree_renameM' tbl (.op o a) ξ; have he := Expr.renameM_eval (.op o a) hξ
      dsimp only [Expr.renameM] at hq he; simp only [Expr.renameM, SuppE] at hv ⊢
      rwa [hq, he] at hv
  | _ => exact suppE_default_renameM tbl _ ξ ρ ρ' hξ hv

/-- `SuppC` transports backwards along a variable renaming. -/
theorem suppC_of_renameM {I : Iface S₀ T} (tbl : OpQTbl O T') {Γ Δ t} (c : Comp O I Γ t)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ)
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) {v : t.denote}
    (hv : SuppC tbl (c.renameM ξ) ρ' v) : SuppC tbl c ρ v := by
  induction c generalizing Δ with
  | ret _ => exact suppE_of_renameM tbl _ ξ ρ ρ' hξ hv
  | bind _ _ i1 i2 =>
      obtain ⟨_, h1, h2⟩ := hv
      exact ⟨_, i1 ξ ρ ρ' hξ h1, i2 (liftRen ξ) _ _ (get_liftRen hξ _) h2⟩
  | ite _ _ _ i1 i2 =>
      obtain ⟨vb, h1, h2⟩ := hv; refine ⟨vb, suppE_of_renameM tbl _ ξ ρ ρ' hξ h1, ?_⟩
      cases vb <;> [exact i2 ξ ρ ρ' hξ h2; exact i1 ξ ρ ρ' hξ h2]
  | caseOpt _ _ _ i1 i2 =>
      obtain ⟨ve, h1, h2⟩ := hv; refine ⟨ve, suppE_of_renameM tbl _ ξ ρ ρ' hξ h1, ?_⟩
      cases ve <;> [exact i1 ξ ρ ρ' hξ h2; exact i2 (liftRen ξ) _ _ (get_liftRen hξ _) h2]
  | caseSum _ _ _ i1 i2 =>
      obtain ⟨ve, h1, h2⟩ := hv; refine ⟨ve, suppE_of_renameM tbl _ ξ ρ ρ' hξ h1, ?_⟩
      cases ve <;> [exact i1 (liftRen ξ) _ _ (get_liftRen hξ _) h2;
                    exact i2 (liftRen ξ) _ _ (get_liftRen hξ _) h2]
  | _ => trivial

end SuppEngine

end Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore
