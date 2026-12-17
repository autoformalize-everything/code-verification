/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.QueryEmulP -- proof-setup: allow-public-import

/-!
# Heterogeneous step lemmas for `Emul` and `φ`-interpreted refinement

Lockstep constructor rules at concrete environments `ρ'`, `ρ` for `Emul` (`eh_*`) and
`simulateQ φ` (`el_*`) when target and source contexts/result types differ.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open ReductionDsl (Sig Ty Comp Ops Iface Env Expr)

namespace Computational.Proofs.ReductionDsl.QueryEmul

section Hetero

variable {S : Sig} {ι : Type} {T : OracleSpec.{0} ι} {O : Ops S} {I : ReductionDsl.Iface S T}
  {skip : ι → Prop} {Γ' Γ : List (Ty S)} {t' t : Ty S}

theorem eh_bind {a' a : Ty S} {R : t'.denote → t.denote → Prop} (Ra : a'.denote → a.denote → Prop)
    {c' : Comp O I Γ' a'} {c : Comp O I Γ a} {k' : Comp O I (a' :: Γ') t'} {k : Comp O I (a :: Γ) t}
    {ρ' : Env Γ'} {ρ : Env Γ} (h : Emul skip Ra (c'.eval ρ') (c.eval ρ))
    (hk : ∀ x' x, Ra x' x → Emul skip R (k'.eval (.cons x' ρ')) (k.eval (.cons x ρ))) :
    Emul skip R ((Comp.bind c' k').eval ρ') ((Comp.bind c k).eval ρ) := h.bind hk

theorem eh_bindEq {a : Ty S} {R : t'.denote → t.denote → Prop}
    {c' : Comp O I Γ' a} {c : Comp O I Γ a} {k' : Comp O I (a :: Γ') t'} {k : Comp O I (a :: Γ) t}
    {ρ' : Env Γ'} {ρ : Env Γ} (h : Emul skip (· = ·) (c'.eval ρ') (c.eval ρ))
    (hk : ∀ x, Emul skip R (k'.eval (.cons x ρ')) (k.eval (.cons x ρ))) :
    Emul skip R ((Comp.bind c' k').eval ρ') ((Comp.bind c k).eval ρ) :=
  eh_bind _ h fun x' _ hx => hx ▸ hk x'

theorem eh_letEq {a : Ty S} {R : t'.denote → t.denote → Prop}
    {e' : Expr O Γ' a} {e : Expr O Γ a} {k' : Comp O I (a :: Γ') t'} {k : Comp O I (a :: Γ) t}
    {ρ' : Env Γ'} {ρ : Env Γ} (he : e'.eval ρ' = e.eval ρ)
    (hk : ∀ x, Emul skip R (k'.eval (.cons x ρ')) (k.eval (.cons x ρ))) :
    Emul skip R ((Comp.bind (.ret e') k').eval ρ') ((Comp.bind (.ret e) k).eval ρ) := by
  simp only [Comp.eval, pure_bind, he]; exact hk _

theorem eh_letEqH {a : Ty S} {R : t'.denote → t.denote → Prop}
    {e' : Expr O Γ' a} {e : Expr O Γ a} {k' : Comp O I (a :: Γ') t'} {k : Comp O I (a :: Γ) t}
    {ρ' : Env Γ'} {ρ : Env Γ} (he : e'.eval ρ' = e.eval ρ)
    (hk : ∀ x, x = e.eval ρ → Emul skip R (k'.eval (.cons x ρ')) (k.eval (.cons x ρ))) :
    Emul skip R ((Comp.bind (.ret e') k').eval ρ') ((Comp.bind (.ret e) k).eval ρ) := by
  simp only [Comp.eval, pure_bind, he]; exact hk _ rfl

theorem eh_let {a' a : Ty S} {R : t'.denote → t.denote → Prop}
    {e' : Expr O Γ' a'} {e : Expr O Γ a} {k' : Comp O I (a' :: Γ') t'} {k : Comp O I (a :: Γ) t}
    {ρ' : Env Γ'} {ρ : Env Γ}
    (hk : Emul skip R (k'.eval (.cons (e'.eval ρ') ρ')) (k.eval (.cons (e.eval ρ) ρ))) :
    Emul skip R ((Comp.bind (.ret e') k').eval ρ') ((Comp.bind (.ret e) k).eval ρ) := by
  simpa only [Comp.eval, pure_bind] using hk

theorem eh_letL {a' : Ty S} {R : t'.denote → t.denote → Prop}
    {e' : Expr O Γ' a'} {k' : Comp O I (a' :: Γ') t'} {c : Comp O I Γ t} {ρ' : Env Γ'} {ρ : Env Γ}
    (hk : Emul skip R (k'.eval (.cons (e'.eval ρ') ρ')) (c.eval ρ)) :
    Emul skip R ((Comp.bind (.ret e') k').eval ρ') (c.eval ρ) := by
  simpa only [Comp.eval, pure_bind] using hk

theorem eh_bindL {a' : Ty S} {R : t'.denote → t.denote → Prop}
    {c' : Comp O I Γ' a'} {k' : Comp O I (a' :: Γ') t'} {c : Comp O I Γ t} {ρ' : Env Γ'} {ρ : Env Γ}
    (h₀ : Emul.SkipOnly skip (c'.eval ρ'))
    (hk : ∀ x', Emul skip R (k'.eval (.cons x' ρ')) (c.eval ρ)) :
    Emul skip R ((Comp.bind c' k').eval ρ') (c.eval ρ) := Emul.left_bind h₀ hk

theorem eh_ite {R : t'.denote → t.denote → Prop}
    {b' : Expr O Γ' .bool} {b : Expr O Γ .bool} {c' d' : Comp O I Γ' t'} {c d : Comp O I Γ t}
    {ρ' : Env Γ'} {ρ : Env Γ} (hb : b'.eval ρ' = b.eval ρ)
    (hc : Emul skip R (c'.eval ρ') (c.eval ρ)) (hd : Emul skip R (d'.eval ρ') (d.eval ρ)) :
    Emul skip R ((Comp.ite b' c' d').eval ρ') ((Comp.ite b c d).eval ρ) := by
  simp only [Comp.eval, hb]; cases b.eval ρ <;> first | exact hd | exact hc

theorem eh_iteL_true {R : t'.denote → t.denote → Prop}
    {b' : Expr O Γ' .bool} {c' d' : Comp O I Γ' t'} {c : Comp O I Γ t} {ρ' : Env Γ'} {ρ : Env Γ}
    (hb : b'.eval ρ' = true) (h : Emul skip R (c'.eval ρ') (c.eval ρ)) :
    Emul skip R ((Comp.ite b' c' d').eval ρ') (c.eval ρ) := by
  simpa only [Comp.eval, hb, ↓reduceIte] using h

theorem eh_iteL_false {R : t'.denote → t.denote → Prop}
    {b' : Expr O Γ' .bool} {c' d' : Comp O I Γ' t'} {c : Comp O I Γ t} {ρ' : Env Γ'} {ρ : Env Γ}
    (hb : b'.eval ρ' = false) (h : Emul skip R (d'.eval ρ') (c.eval ρ)) :
    Emul skip R ((Comp.ite b' c' d').eval ρ') (c.eval ρ) := by
  simpa only [Comp.eval, hb, Bool.false_eq_true, ↓reduceIte] using h

theorem eh_caseOpt {a : Ty S} {R : t'.denote → t.denote → Prop}
    {e' : Expr O Γ' (.opt a)} {e : Expr O Γ (.opt a)} {n' : Comp O I Γ' t'} {n : Comp O I Γ t}
    {s' : Comp O I (a :: Γ') t'} {s : Comp O I (a :: Γ) t} {ρ' : Env Γ'} {ρ : Env Γ}
    (he : e'.eval ρ' = e.eval ρ) (hn : Emul skip R (n'.eval ρ') (n.eval ρ))
    (hs : ∀ x, Emul skip R (s'.eval (.cons x ρ')) (s.eval (.cons x ρ))) :
    Emul skip R ((Comp.caseOpt e' n' s').eval ρ') ((Comp.caseOpt e n s).eval ρ) := by
  simp only [Comp.eval, he]; cases e.eval ρ with | none => exact hn | some x => exact hs x

theorem eh_caseSum {a b : Ty S} {R : t'.denote → t.denote → Prop}
    {e' : Expr O Γ' (.sum a b)} {e : Expr O Γ (.sum a b)}
    {l' : Comp O I (a :: Γ') t'} {l : Comp O I (a :: Γ) t}
    {r' : Comp O I (b :: Γ') t'} {r : Comp O I (b :: Γ) t} {ρ' : Env Γ'} {ρ : Env Γ}
    (he : e'.eval ρ' = e.eval ρ)
    (hl : ∀ x, Emul skip R (l'.eval (.cons x ρ')) (l.eval (.cons x ρ)))
    (hr : ∀ y, Emul skip R (r'.eval (.cons y ρ')) (r.eval (.cons y ρ))) :
    Emul skip R ((Comp.caseSum e' l' r').eval ρ') ((Comp.caseSum e l r).eval ρ) := by
  simp only [Comp.eval, he]; cases e.eval ρ with | inl x => exact hl x | inr y => exact hr y

theorem eh_ret {R : t'.denote → t.denote → Prop} {e' : Expr O Γ' t'} {e : Expr O Γ t}
    {ρ' : Env Γ'} {ρ : Env Γ} (hr : R (e'.eval ρ') (e.eval ρ)) :
    Emul skip R ((Comp.ret e' : Comp O I Γ' t').eval ρ') ((Comp.ret e : Comp O I Γ t).eval ρ) :=
  .pure hr

theorem eval_query_congr (g : I.Tag) {e' : Expr O Γ' (I.dom g)} {e : Expr O Γ (I.dom g)}
    {ρ' : Env Γ'} {ρ : Env Γ} (he : e'.eval ρ' = e.eval ρ) :
    (Comp.query g e' : Comp O I Γ' _).eval ρ' = (Comp.query g e : Comp O I Γ _).eval ρ := by
  simp only [Comp.eval]; rw [he]

theorem eval_sample_congr (s : I.smp.Samp) {e' : Expr O Γ' (I.smp.sDom s)}
    {e : Expr O Γ (I.smp.sDom s)} {ρ' : Env Γ'} {ρ : Env Γ} (he : e'.eval ρ' = e.eval ρ) :
    (Comp.sample s e' : Comp O I Γ' _).eval ρ' = (Comp.sample s e : Comp O I Γ _).eval ρ := by
  simp only [Comp.eval, he]

section Phi

variable {ι' : Type} {T' : OracleSpec.{0} ι'} (φ : QueryImpl T (OracleComp T'))

theorem el_bind {a' a : Ty S} {f : t.denote → t'.denote} (fa : a.denote → a'.denote)
    {c' : Comp O I Γ' a'} {c : Comp O I Γ a} {k' : Comp O I (a' :: Γ') t'} {k : Comp O I (a :: Γ) t}
    {ρ' : Env Γ'} {ρ : Env Γ} (h : simulateQ φ (c'.eval ρ') = fa <$> simulateQ φ (c.eval ρ))
    (hk : ∀ x, simulateQ φ (k'.eval (.cons (fa x) ρ')) = f <$> simulateQ φ (k.eval (.cons x ρ))) :
    simulateQ φ ((Comp.bind c' k').eval ρ') = f <$> simulateQ φ ((Comp.bind c k).eval ρ) := by
  simp only [Comp.eval, simulateQ_bind, h, bind_map_left, map_bind]; exact bind_congr hk

theorem el_bindEq {a : Ty S} {f : t.denote → t'.denote}
    {c' : Comp O I Γ' a} {c : Comp O I Γ a} {k' : Comp O I (a :: Γ') t'} {k : Comp O I (a :: Γ) t}
    {ρ' : Env Γ'} {ρ : Env Γ} (h : simulateQ φ (c'.eval ρ') = simulateQ φ (c.eval ρ))
    (hk : ∀ x, simulateQ φ (k'.eval (.cons x ρ')) = f <$> simulateQ φ (k.eval (.cons x ρ))) :
    simulateQ φ ((Comp.bind c' k').eval ρ') = f <$> simulateQ φ ((Comp.bind c k).eval ρ) :=
  el_bind φ id (by rw [h, id_map]) hk

theorem el_letEq {a : Ty S} {f : t.denote → t'.denote}
    {e' : Expr O Γ' a} {e : Expr O Γ a} {k' : Comp O I (a :: Γ') t'} {k : Comp O I (a :: Γ) t}
    {ρ' : Env Γ'} {ρ : Env Γ} (he : e'.eval ρ' = e.eval ρ)
    (hk : ∀ x, simulateQ φ (k'.eval (.cons x ρ')) = f <$> simulateQ φ (k.eval (.cons x ρ))) :
    simulateQ φ ((Comp.bind (.ret e') k').eval ρ') =
      f <$> simulateQ φ ((Comp.bind (.ret e) k).eval ρ) := by
  simp only [Comp.eval, pure_bind, he]; exact hk _

theorem el_letEqH {a : Ty S} {f : t.denote → t'.denote}
    {e' : Expr O Γ' a} {e : Expr O Γ a} {k' : Comp O I (a :: Γ') t'} {k : Comp O I (a :: Γ) t}
    {ρ' : Env Γ'} {ρ : Env Γ} (he : e'.eval ρ' = e.eval ρ)
    (hk : ∀ x, x = e.eval ρ →
      simulateQ φ (k'.eval (.cons x ρ')) = f <$> simulateQ φ (k.eval (.cons x ρ))) :
    simulateQ φ ((Comp.bind (.ret e') k').eval ρ') =
      f <$> simulateQ φ ((Comp.bind (.ret e) k).eval ρ) := by
  simp only [Comp.eval, pure_bind, he]; exact hk _ rfl

theorem el_let {a' a : Ty S} {f : t.denote → t'.denote}
    {e' : Expr O Γ' a'} {e : Expr O Γ a} {k' : Comp O I (a' :: Γ') t'} {k : Comp O I (a :: Γ) t}
    {ρ' : Env Γ'} {ρ : Env Γ}
    (hk : simulateQ φ (k'.eval (.cons (e'.eval ρ') ρ')) =
      f <$> simulateQ φ (k.eval (.cons (e.eval ρ) ρ))) :
    simulateQ φ ((Comp.bind (.ret e') k').eval ρ') =
      f <$> simulateQ φ ((Comp.bind (.ret e) k).eval ρ) := by
  simpa only [Comp.eval, pure_bind] using hk

theorem el_letL {a' : Ty S} {f : t.denote → t'.denote}
    {e' : Expr O Γ' a'} {k' : Comp O I (a' :: Γ') t'} {c : Comp O I Γ t} {ρ' : Env Γ'} {ρ : Env Γ}
    (hk : simulateQ φ (k'.eval (.cons (e'.eval ρ') ρ')) = f <$> simulateQ φ (c.eval ρ)) :
    simulateQ φ ((Comp.bind (.ret e') k').eval ρ') = f <$> simulateQ φ (c.eval ρ) := by
  simpa only [Comp.eval, pure_bind] using hk

theorem el_bindL {a' : Ty S} {f : t.denote → t'.denote}
    {c' : Comp O I Γ' a'} {k' : Comp O I (a' :: Γ') t'} {c : Comp O I Γ t} {ρ' : Env Γ'} {ρ : Env Γ}
    (u : a'.denote) (h₀ : simulateQ φ (c'.eval ρ') = pure u)
    (hk : simulateQ φ (k'.eval (.cons u ρ')) = f <$> simulateQ φ (c.eval ρ)) :
    simulateQ φ ((Comp.bind c' k').eval ρ') = f <$> simulateQ φ (c.eval ρ) := by
  simpa only [Comp.eval, simulateQ_bind, h₀, pure_bind] using hk

theorem el_bindLH {a' : Ty S} {f : t.denote → t'.denote}
    {c' : Comp O I Γ' a'} {k' : Comp O I (a' :: Γ') t'} {c : Comp O I Γ t} {ρ' : Env Γ'} {ρ : Env Γ}
    (u : a'.denote) (h₀ : simulateQ φ (c'.eval ρ') = pure u)
    (hk : ∀ x', x' = u → simulateQ φ (k'.eval (.cons x' ρ')) = f <$> simulateQ φ (c.eval ρ)) :
    simulateQ φ ((Comp.bind c' k').eval ρ') = f <$> simulateQ φ (c.eval ρ) :=
  el_bindL φ u h₀ (hk u rfl)

theorem el_ite {f : t.denote → t'.denote}
    {b' : Expr O Γ' .bool} {b : Expr O Γ .bool} {c' d' : Comp O I Γ' t'} {c d : Comp O I Γ t}
    {ρ' : Env Γ'} {ρ : Env Γ} (hb : b'.eval ρ' = b.eval ρ)
    (hc : simulateQ φ (c'.eval ρ') = f <$> simulateQ φ (c.eval ρ))
    (hd : simulateQ φ (d'.eval ρ') = f <$> simulateQ φ (d.eval ρ)) :
    simulateQ φ ((Comp.ite b' c' d').eval ρ') = f <$> simulateQ φ ((Comp.ite b c d).eval ρ) := by
  simp only [Comp.eval, hb]; cases b.eval ρ <;> first | exact hd | exact hc

theorem el_iteL_true {f : t.denote → t'.denote}
    {b' : Expr O Γ' .bool} {c' d' : Comp O I Γ' t'} {c : Comp O I Γ t} {ρ' : Env Γ'} {ρ : Env Γ}
    (hb : b'.eval ρ' = true) (h : simulateQ φ (c'.eval ρ') = f <$> simulateQ φ (c.eval ρ)) :
    simulateQ φ ((Comp.ite b' c' d').eval ρ') = f <$> simulateQ φ (c.eval ρ) := by
  simpa only [Comp.eval, hb, ↓reduceIte] using h

theorem el_iteL_false {f : t.denote → t'.denote}
    {b' : Expr O Γ' .bool} {c' d' : Comp O I Γ' t'} {c : Comp O I Γ t} {ρ' : Env Γ'} {ρ : Env Γ}
    (hb : b'.eval ρ' = false) (h : simulateQ φ (d'.eval ρ') = f <$> simulateQ φ (c.eval ρ)) :
    simulateQ φ ((Comp.ite b' c' d').eval ρ') = f <$> simulateQ φ (c.eval ρ) := by
  simpa only [Comp.eval, hb, Bool.false_eq_true, ↓reduceIte] using h

theorem el_caseOpt {a : Ty S} {f : t.denote → t'.denote}
    {e' : Expr O Γ' (.opt a)} {e : Expr O Γ (.opt a)} {n' : Comp O I Γ' t'} {n : Comp O I Γ t}
    {s' : Comp O I (a :: Γ') t'} {s : Comp O I (a :: Γ) t} {ρ' : Env Γ'} {ρ : Env Γ}
    (he : e'.eval ρ' = e.eval ρ) (hn : simulateQ φ (n'.eval ρ') = f <$> simulateQ φ (n.eval ρ))
    (hs : ∀ x, simulateQ φ (s'.eval (.cons x ρ')) = f <$> simulateQ φ (s.eval (.cons x ρ))) :
    simulateQ φ ((Comp.caseOpt e' n' s').eval ρ') =
      f <$> simulateQ φ ((Comp.caseOpt e n s).eval ρ) := by
  simp only [Comp.eval, he]; cases e.eval ρ with | none => exact hn | some x => exact hs x

theorem el_caseSum {a b : Ty S} {f : t.denote → t'.denote}
    {e' : Expr O Γ' (.sum a b)} {e : Expr O Γ (.sum a b)}
    {l' : Comp O I (a :: Γ') t'} {l : Comp O I (a :: Γ) t}
    {r' : Comp O I (b :: Γ') t'} {r : Comp O I (b :: Γ) t} {ρ' : Env Γ'} {ρ : Env Γ}
    (he : e'.eval ρ' = e.eval ρ)
    (hl : ∀ x, simulateQ φ (l'.eval (.cons x ρ')) = f <$> simulateQ φ (l.eval (.cons x ρ)))
    (hr : ∀ y, simulateQ φ (r'.eval (.cons y ρ')) = f <$> simulateQ φ (r.eval (.cons y ρ))) :
    simulateQ φ ((Comp.caseSum e' l' r').eval ρ') =
      f <$> simulateQ φ ((Comp.caseSum e l r).eval ρ) := by
  simp only [Comp.eval, he]; cases e.eval ρ with | inl x => exact hl x | inr y => exact hr y

theorem el_ret {f : t.denote → t'.denote} {e' : Expr O Γ' t'} {e : Expr O Γ t}
    {ρ' : Env Γ'} {ρ : Env Γ} (hr : e'.eval ρ' = f (e.eval ρ)) :
    simulateQ φ ((Comp.ret e' : Comp O I Γ' t').eval ρ') =
      f <$> simulateQ φ ((Comp.ret e : Comp O I Γ t).eval ρ) := by
  simp only [Comp.eval, simulateQ_pure, map_pure, hr]

end Phi

end Hetero

end Computational.Proofs.ReductionDsl.QueryEmul
