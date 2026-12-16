/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import

/-! # Run-local (size-dependent) site sums (`DynSites`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.DynSites

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Interface (wireEval gsupp AnsPred)
open ExprCompile (ExtCode)
open CompCompile (ExtCodeC)
open CompXBExact (exactX SitesOK exprExtra_eq_exprWork)
open GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls exprWork_mono_calls)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

local notation "loopX" => Computational.Proofs.WordRAM.Compile.ExprCompile.loopX

/-- Size-cost op table on ops in `P`: `opX o x ≤ κc · cost o + κw · sz o x`. -/
@[expose] def OpTableOKSize (opX : (o : O.Op) → (O.dom o).denote → ℕ) (P : O.Op → Prop)
    (κc κw : ℕ) (sz : (o : O.Op) → (O.dom o).denote → ℕ) : Prop :=
  ∀ (o : O.Op), P o → ∀ (x : (O.dom o).denote), opX o x ≤ κc * O.cost o + κw * sz o x

theorem OpTableOKSize.mono {opX : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop}
    {κc κw κc' κw' : ℕ} {sz sz' : (o : O.Op) → (O.dom o).denote → ℕ}
    (h : OpTableOKSize opX P κc κw sz) (hc : κc ≤ κc') (hw : κw ≤ κw')
    (hs : ∀ o, P o → ∀ x, sz o x ≤ sz' o x) : OpTableOKSize opX P κc' κw' sz' := fun o ho x =>
  (h o ho x).trans (Nat.add_le_add (Nat.mul_le_mul_right _ hc) (Nat.mul_le_mul hw (hs o ho x)))

/-- Run-local site weights on actual operands. -/
structure SiteD (O : Ops S) (I : Iface S T) where
  f : (o : O.Op) → (O.dom o).denote → ℕ
  s : (s : I.smp.Samp) → (I.smp.sDom s).denote → ℕ
  q : (g : I.Tag) → (I.dom g).denote → ℕ

/-- Site weights from a size measure: `f o x = κc · cost o + κw · sz o x`. -/
@[expose] def SiteD.ofSize (κc κw : ℕ) (sz : (o : O.Op) → (O.dom o).denote → ℕ)
    (s : (s : I.smp.Samp) → (I.smp.sDom s).denote → ℕ) (q : (g : I.Tag) → (I.dom g).denote → ℕ) :
    SiteD O I := ⟨fun o x => κc * O.cost o + κw * sz o x, s, q⟩

/-- Run-local site sum of `cm` at `ρ`. -/
@[expose] noncomputable def dynX (A : AnsPred I) (W : SiteD O I) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Env Γ → Nat
  | _, _, .ret e, ρ => exprWork W.f e ρ
  | _, _, .bind c k, ρ => dynX A W c ρ +
      sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval c ρ))
  | _, _, .ite b c d, ρ =>
      exprWork W.f b ρ + (if b.eval ρ then dynX A W c ρ else dynX A W d ρ)
  | _, _, .caseOpt e n s, ρ => exprWork W.f e ρ +
      Option.elim (e.eval ρ) (dynX A W n ρ) (fun v => dynX A W s (.cons v ρ))
  | _, _, .caseSum e l r, ρ => exprWork W.f e ρ +
      Sum.elim (fun a => dynX A W l (.cons a ρ)) (fun b => dynX A W r (.cons b ρ)) (e.eval ρ)
  | _, _, .sample s e, ρ => exprWork W.f e ρ + W.s s (e.eval ρ)
  | _, _, .query g e, ρ => exprWork W.f e ρ + W.q g (e.eval ρ)
  | _, _, .iter n e body, ρ => exprWork W.f e ρ + n * sSup {v | ∃ k < n, ∃ a ∈ gsupp I A
      (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
        v = dynX A W body (.cons a ρ)}
  | _, _, .findM K l p, ρ => exprWork W.f l ρ + loopX K (l.eval ρ) (fun x => dynX A W p (.cons x ρ))
  | _, _, .anyM K l p, ρ => exprWork W.f l ρ + loopX K (l.eval ρ) (fun x => dynX A W p (.cons x ρ))
  | _, _, .mapM K l f, ρ => exprWork W.f l ρ + loopX K (l.eval ρ) (fun x => dynX A W f (.cons x ρ))
  | _, _, .consumeFirstM K l p mk, ρ => exprWork W.f l ρ +
      loopX K (l.eval ρ) (fun x => dynX A W p (.cons x ρ) + exprWork W.f mk (.cons x ρ))
  | _, _, .foldM K l z f, ρ => exprWork W.f l ρ + exprWork W.f z ρ + K * sSup {v | ∃ k < K,
      ∃ x ∈ (l.eval ρ).take K, ∃ acc ∈ gsupp I A (_root_.ReductionDsl.foldML
        (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)),
        v = dynX A W f (.cons x (.cons acc ρ))}

private theorem bdd_iter {α : Type} (n : Nat) (U : Nat → Set α) (g : α → Nat)
    (hU : ∀ k, (U k).Finite) : BddAbove {v | ∃ k < n, ∃ a ∈ U k, v = g a} := by
  refine Set.Finite.bddAbove ((Set.finite_Iio n).biUnion fun k _ => (hU k).image g) |>.mono ?_
  rintro _ ⟨k, hk, a, ha, rfl⟩; exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩

private theorem bdd_fold {α β : Type} (K : Nat) (L : List α) (U : Nat → Set β) (g : α → β → Nat)
    (hU : ∀ k, (U k).Finite) : BddAbove {v | ∃ k < K, ∃ x ∈ L, ∃ acc ∈ U k, v = g x acc} := by
  refine Set.Finite.bddAbove ((Set.finite_Iio K).biUnion fun k _ =>
    (List.finite_toSet L).biUnion fun x _ => (hU k).image (g x)) |>.mono ?_
  rintro _ ⟨k, hk, x, hx, acc, ha, rfl⟩
  exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, ha, rfl⟩)

private theorem sum_map_le {α : Type} (f g : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => le_rfl
  | x :: xs, h => by
      have := h x (by simp); have := sum_map_le f g xs fun y hy => h y (by simp [hy])
      simp only [List.map_cons, List.sum_cons]; omega

theorem loopX_mono {α : Type} (K : Nat) (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs.take K, f x ≤ g x) : loopX K xs f ≤ loopX K xs g := sum_map_le f g _ h

/-- Run-local soundness: `SitesOK A R cm ρ → exactX A E EC cm ρ ≤ dynX A W cm ρ`. -/
theorem exactX_le_dynX (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) (W : SiteD O I)
    (hfin : GsuppFiniteAll I A)
    (R : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop)
    (hec : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), R e ρ →
      ExprCalls (fun o x => E.opX o x ≤ W.f o x) e ρ)
    (hsc : ∀ s {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ), R e ρ →
      EC.sampX s (e.eval ρ) ≤ W.s s (e.eval ρ))
    (hqc : ∀ g {Γ : List (Ty S)} (e : Expr O Γ (I.dom g)) (ρ : Env Γ), R e ρ →
      EC.queryX g (e.eval ρ) ≤ W.q g (e.eval ρ)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      SitesOK A R cm ρ → exactX A E EC cm ρ ≤ dynX A W cm ρ := by
  have hx : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), R e ρ →
      Computational.Proofs.WordRAM.Compile.ExprCompile.exprExtra E e ρ ≤ exprWork W.f e ρ :=
    fun e ρ h => by rw [exprExtra_eq_exprWork]; exact exprWork_mono_calls e ρ (hec e ρ h)
  intro Γ t cm
  induction cm with
  | ret e => exact fun ρ hR => hx e ρ hR
  | sample s e => exact fun ρ hR => Nat.add_le_add (hx e ρ hR) (hsc s e ρ hR)
  | query g e => exact fun ρ hR => Nat.add_le_add (hx e ρ hR) (hqc g e ρ hR)
  | bind c k ihc ihk =>
    intro ρ hR; simp only [SitesOK] at hR; simp only [exactX, dynX]
    refine Nat.add_le_add (ihc ρ hR.1) (csSup_le' fun _ ⟨x, hxs, hx'⟩ => hx' ▸ (ihk _ (hR.2 x hxs)).trans
      (le_csSup (((hfin _).image (fun x => dynX A W k (.cons x ρ))).bddAbove) ⟨x, hxs, rfl⟩))
  | ite b c d ihc ihd =>
    intro ρ hR; simp only [SitesOK] at hR; simp only [exactX, dynX]; have := hx b ρ hR.1
    split
    · next hbt => have := ihc ρ (hR.2.1 hbt); omega
    · next hbf => have := ihd ρ (hR.2.2 (by simpa using hbf)); omega
  | caseOpt e n s ihn ihs =>
    intro ρ hR; simp only [SitesOK] at hR; simp only [exactX, dynX]
    have := hx e ρ hR.1; obtain ⟨-, hR⟩ := hR; revert hR
    cases e.eval ρ with
    | none => intro hR; have := ihn ρ hR; simp only [Option.elim]; omega
    | some v => intro hR; have := ihs (.cons v ρ) hR; simp only [Option.elim]; omega
  | caseSum e l r ihl ihr =>
    intro ρ hR; simp only [SitesOK] at hR; simp only [exactX, dynX]
    have := hx e ρ hR.1; obtain ⟨-, hR⟩ := hR; revert hR
    cases e.eval ρ with
    | inl a => intro hR; have := ihl (.cons a ρ) hR; simp only [Sum.elim]; omega
    | inr b => intro hR; have := ihr (.cons b ρ) hR; simp only [Sum.elim]; omega
  | iter n e _ ih =>
    intro ρ hR; simp only [SitesOK] at hR; simp only [exactX, dynX]
    refine Nat.add_le_add (hx e ρ hR.1) (Nat.mul_le_mul_left n (csSup_le' fun _ ⟨k, hk, a, ha, hv⟩ =>
      hv ▸ (ih _ (hR.2 k hk a ha)).trans (le_csSup (bdd_iter n _ _ fun _ => hfin _) ⟨k, hk, a, ha, rfl⟩)))
  | findM K l _ ih | anyM K l _ ih | mapM K l _ ih =>
    exact fun ρ hR => Nat.add_le_add (hx l ρ hR.1) (loopX_mono K _ _ _ fun x hxs => ih _ (hR.2 x hxs))
  | consumeFirstM K l _ mk ih =>
    exact fun ρ hR => Nat.add_le_add (hx l ρ hR.1)
      (loopX_mono K _ _ _ fun x hxs => Nat.add_le_add (ih _ (hR.2 x hxs).1) (hx mk _ (hR.2 x hxs).2))
  | foldM K l z _ ih =>
    intro ρ hR; simp only [SitesOK] at hR; simp only [exactX, dynX]
    refine Nat.add_le_add (Nat.add_le_add (hx l ρ hR.1) (hx z ρ hR.2.1))
      (Nat.mul_le_mul_left K (csSup_le' fun _ ⟨k, hk, x, hxs, acc, ha, hv⟩ =>
        hv ▸ (ih _ (hR.2.2 k hk x hxs acc ha)).trans (le_csSup (bdd_fold K _ _ _ fun _ => hfin _) ⟨k, hk, x, hxs, acc, ha, rfl⟩)))

/-- Run-local soundness from a size-cost op table. -/
theorem exactX_le_dynX_size (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (hfin : GsuppFiniteAll I A) {P : O.Op → Prop} {κc κw : ℕ}
    {sz : (o : O.Op) → (O.dom o).denote → ℕ} (hop : OpTableOKSize E.opX P κc κw sz)
    (s : (s : I.smp.Samp) → (I.smp.sDom s).denote → ℕ) (q : (g : I.Tag) → (I.dom g).denote → ℕ)
    (R : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop)
    (hR : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), R e ρ → ExprCalls (fun o _ => P o) e ρ)
    (hsc : ∀ s' {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s')) (ρ : Env Γ), R e ρ → EC.sampX s' (e.eval ρ) ≤ s s' (e.eval ρ))
    (hqc : ∀ g {Γ : List (Ty S)} (e : Expr O Γ (I.dom g)) (ρ : Env Γ), R e ρ → EC.queryX g (e.eval ρ) ≤ q g (e.eval ρ))
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) (hS : SitesOK A R cm ρ) :
    exactX A E EC cm ρ ≤ dynX A (SiteD.ofSize κc κw sz s q) cm ρ :=
  exactX_le_dynX A E EC _ hfin R
    (fun e ρ h => Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls.imp (fun o x hx => hop o hx x) e ρ (hR e ρ h))
    hsc hqc cm ρ hS

end Computational.Proofs.WordRAM.Compile.DynSites
