/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.CostAlg.RedHonest  -- proof-setup: allow-public-import
import ProofLib.Solvers
meta import ProofLib.Solvers

/-! # Exact extra time and its honest reachable-state bound (`CompXBExact`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompXBExact

open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum SiteW)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface OpsSizeHonest SampSizeHonest
  Ty.fits_mono Env.fits_cons Env.fits_mono Expr.fits_eval Comp.nq)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval gsupp AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC CompXB)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (Comp.fits_gsupp)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

local notation "loopX" => Computational.Proofs.WordRAM.Compile.ExprCompile.loopX

@[expose] noncomputable def exactX (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Env Γ → Nat
  | _, _, .ret e, ρ => exprExtra E e ρ
  | _, _, .bind c k, ρ => exactX A E EC c ρ +
      sSup ((fun x => exactX A E EC k (.cons x ρ)) '' gsupp I A (wireEval c ρ))
  | _, _, .ite b c d, ρ =>
      exprExtra E b ρ + (if b.eval ρ then exactX A E EC c ρ else exactX A E EC d ρ)
  | _, _, .caseOpt e n s, ρ => exprExtra E e ρ +
      Option.elim (e.eval ρ) (exactX A E EC n ρ) (fun v => exactX A E EC s (.cons v ρ))
  | _, _, .caseSum e l r, ρ => exprExtra E e ρ +
      Sum.elim (fun a => exactX A E EC l (.cons a ρ)) (fun b => exactX A E EC r (.cons b ρ))
        (e.eval ρ)
  | _, _, .sample s e, ρ => exprExtra E e ρ + EC.sampX s (e.eval ρ)
  | _, _, .query g e, ρ => exprExtra E e ρ + EC.queryX g (e.eval ρ)
  | _, _, .iter n e body, ρ => exprExtra E e ρ + n * sSup {v | ∃ k < n, ∃ a ∈ gsupp I A
      (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
        v = exactX A E EC body (.cons a ρ)}
  | _, _, .findM K l p, ρ | _, _, .anyM K l p, ρ | _, _, .mapM K l p, ρ =>
      exprExtra E l ρ + loopX K (l.eval ρ) (fun x => exactX A E EC p (.cons x ρ))
  | _, _, .consumeFirstM K l p mk, ρ => exprExtra E l ρ +
      loopX K (l.eval ρ) (fun x => exactX A E EC p (.cons x ρ) + exprExtra E mk (.cons x ρ))
  | _, _, .foldM K l z f, ρ => exprExtra E l ρ + exprExtra E z ρ + K * sSup {v | ∃ k < K,
      ∃ x ∈ (l.eval ρ).take K, ∃ acc ∈ gsupp I A (_root_.ReductionDsl.foldML
        (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)),
        v = exactX A E EC f (.cons x (.cons acc ρ))}

private theorem bdd_iter {α : Type} (n : Nat) (U : Nat → Set α) (g : α → Nat)
    (hU : ∀ k, (U k).Finite) : BddAbove {v | ∃ k < n, ∃ a ∈ U k, v = g a} := by
  refine ((Set.finite_Iio n).biUnion fun k _ => (hU k).image g).bddAbove.mono ?_
  rintro _ ⟨k, hk, a, ha, rfl⟩; exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩

private theorem bdd_fold {α β : Type} (K : Nat) (L : List α) (U : Nat → Set β) (g : α → β → Nat)
    (hU : ∀ k, (U k).Finite) : BddAbove {v | ∃ k < K, ∃ x ∈ L, ∃ acc ∈ U k, v = g x acc} := by
  refine ((Set.finite_Iio K).biUnion fun k _ =>
    (List.finite_toSet L).biUnion fun x _ => (hU k).image (g x)).bddAbove.mono ?_
  rintro _ ⟨k, hk, x, hx, acc, ha, rfl⟩
  exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, ha, rfl⟩)

theorem compXB_exactX (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (hfin : GsuppFiniteAll I A) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), CompXB A E EC cm (exactX A E EC cm)
  | _, _, .ret e => .ret e _ fun _ => le_rfl
  | _, _, .bind c k =>
      .bind c k _ _ _ (compXB_exactX A E EC hfin c) (compXB_exactX A E EC hfin k) fun ρ =>
        ⟨Nat.le_add_right _ _, fun x hx => Nat.add_le_add_left
          (le_csSup (((hfin _).image (fun x => exactX A E EC k (.cons x ρ))).bddAbove) ⟨x, hx, rfl⟩) _⟩
  | _, _, .ite b c d => .ite b c d _ _ _ (compXB_exactX A E EC hfin c) (compXB_exactX A E EC hfin d) fun _ => le_rfl
  | _, _, .caseOpt e n s => .caseOpt e n s _ _ _ (compXB_exactX A E EC hfin n) (compXB_exactX A E EC hfin s) fun _ => le_rfl
  | _, _, .caseSum e l r => .caseSum e l r _ _ _ (compXB_exactX A E EC hfin l) (compXB_exactX A E EC hfin r) fun _ => le_rfl
  | _, _, .sample s e => .sample s e _ fun _ => le_rfl
  | _, _, .query g e => .query g e _ fun _ => le_rfl
  | _, _, .iter n e body =>
      .iter n e body _ _ _ (compXB_exactX A E EC hfin body)
        (fun _ k hk a ha => le_csSup (bdd_iter n _ _ fun _ => hfin _) ⟨k, hk, a, ha, rfl⟩) fun _ => le_rfl
  | _, _, .findM K l p => .findM K l p _ _ (compXB_exactX A E EC hfin p) fun _ => le_rfl
  | _, _, .anyM K l p => .anyM K l p _ _ (compXB_exactX A E EC hfin p) fun _ => le_rfl
  | _, _, .mapM K l f => .mapM K l f _ _ (compXB_exactX A E EC hfin f) fun _ => le_rfl
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l p mk _ _ (compXB_exactX A E EC hfin p) fun _ => le_rfl
  | _, _, .foldM K l z f =>
      .foldM K l z f _ _ _ (compXB_exactX A E EC hfin f)
        (fun _ k hk x hx acc ha => le_csSup (bdd_fold K _ _ _ fun _ => hfin _) ⟨k, hk, x, hx, acc, ha, rfl⟩) fun _ => le_rfl

@[expose] def SitesOK (A : AnsPred I) (R : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Env Γ → Prop
  | _, _, .ret e, ρ => R e ρ
  | _, _, .bind c k, ρ =>
      SitesOK A R c ρ ∧ ∀ x ∈ gsupp I A (wireEval c ρ), SitesOK A R k (.cons x ρ)
  | _, _, .ite b c d, ρ =>
      R b ρ ∧ (b.eval ρ = true → SitesOK A R c ρ) ∧ (b.eval ρ = false → SitesOK A R d ρ)
  | _, _, .caseOpt e n s, ρ =>
      R e ρ ∧ Option.elim (e.eval ρ) (SitesOK A R n ρ) (fun v => SitesOK A R s (.cons v ρ))
  | _, _, .caseSum e l r, ρ => R e ρ ∧
      Sum.elim (fun a => SitesOK A R l (.cons a ρ)) (fun b => SitesOK A R r (.cons b ρ)) (e.eval ρ)
  | _, _, .sample _ e, ρ | _, _, .query _ e, ρ => R e ρ
  | _, _, .iter n e body, ρ => R e ρ ∧ ∀ k < n, ∀ a ∈ gsupp I A
      (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
        SitesOK A R body (.cons a ρ)
  | _, _, .findM K l p, ρ | _, _, .anyM K l p, ρ | _, _, .mapM K l p, ρ =>
      R l ρ ∧ ∀ x ∈ (l.eval ρ).take K, SitesOK A R p (.cons x ρ)
  | _, _, .consumeFirstM K l p mk, ρ => R l ρ ∧
      ∀ x ∈ (l.eval ρ).take K, SitesOK A R p (.cons x ρ) ∧ R mk (.cons x ρ)
  | _, _, .foldM K l z f, ρ => R l ρ ∧ R z ρ ∧ ∀ k < K, ∀ x ∈ (l.eval ρ).take K,
      ∀ acc ∈ gsupp I A (_root_.ReductionDsl.foldML
        (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)),
        SitesOK A R f (.cons x (.cons acc ρ))

theorem sitesOK_true (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t)
    (ρ : Env Γ) : SitesOK A (fun _ _ => True) cm ρ := by
  induction cm with
  | ret _ | sample _ _ | query _ _ => trivial
  | bind _ _ ihc ihk => exact ⟨ihc ρ, fun _ _ => ihk _⟩
  | ite _ _ _ ihc ihd => exact ⟨trivial, fun _ => ihc ρ, fun _ => ihd ρ⟩
  | caseOpt e _ _ ihn ihs => exact ⟨trivial, by cases e.eval ρ <;> [exact ihn ρ; exact ihs _]⟩
  | caseSum e _ _ ihl ihr => exact ⟨trivial, by cases e.eval ρ <;> [exact ihl _; exact ihr _]⟩
  | iter _ _ _ ih => exact ⟨trivial, fun _ _ _ _ => ih _⟩
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih => exact ⟨trivial, fun _ _ => ih _⟩
  | consumeFirstM _ _ _ _ ih => exact ⟨trivial, fun _ _ => ⟨ih _, trivial⟩⟩
  | foldM _ _ _ _ ih => exact ⟨trivial, trivial, fun _ _ _ _ _ _ => ih _⟩

private theorem sum_take_le {α : Type} (K M : Nat) (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs.take K, f x ≤ M) : loopX K xs f ≤ K * M := by
  have hsum : ∀ (ys : List α), (∀ x ∈ ys, f x ≤ M) → (ys.map f).sum ≤ ys.length * M := by
    intro ys hys; induction ys with
    | nil => simp
    | cons y ys ih =>
      have := hys y (by simp); have := ih fun x hx => hys x (by simp [hx])
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; bound_solve
  exact (hsum _ h).trans (Nat.mul_le_mul_right M (List.length_take_le K xs))

private theorem iter_arith {B B₀ c b q n k : Nat} (hk : k + 1 ≤ n)
    (hB : B + (c + n * (b + 1) + 1) + n * q ≤ B₀) :
    B + (c + k * (b + 1) + 1) + k * q + b + q ≤ B₀ := by
  have h1 := Nat.mul_le_mul_right (b + 1) hk; have h2 := Nat.mul_le_mul_right q hk
  simp only [Nat.succ_mul] at h1 h2; bound_solve

theorem exactX_le_compSumRQ (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (hO : OpsSizeHonest O) (hS : SampSizeHonest I.smp) (aB : Nat)
    (hA : ∀ g x y, A g x y → (I.cod g).Fits aB y) {B₀ : Nat} (w : SiteW O I)
    (R : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop)
    (hec : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      ∀ (B : Nat) (ρ : Env Γ), Env.Fits B ρ → B + e.cost ≤ B₀ → R e ρ → exprExtra E e ρ ≤ w.e e)
    (hsc : ∀ s {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ), R e ρ →
      (I.smp.sDom s).Fits B₀ (e.eval ρ) → EC.sampX s (e.eval ρ) ≤ w.s s)
    (hqc : ∀ g {Γ : List (Ty S)} (e : Expr O Γ (I.dom g)) (ρ : Env Γ), R e ρ →
      (I.dom g).Fits B₀ (e.eval ρ) → EC.queryX g (e.eval ρ) ≤ w.q g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      ∀ (B : Nat) (ρ : Env Γ), Env.Fits B ρ → SitesOK A R cm ρ → B + cm.cost + cm.nq * aB ≤ B₀ →
        exactX A E EC cm ρ ≤ compSum w cm := by
  intro Γ t cm
  have hKpos : ∀ {α : Type} {K : Nat} {l : List α} {x : α}, x ∈ l.take K → 1 ≤ K :=
    fun {_ K _ _} hx => match K with | 0 => by simp at hx | _ + 1 => by bound_solve
  have h1mul : ∀ {K m : Nat}, 1 ≤ K → m ≤ K * m := fun {_ m} h => by
    simpa [Nat.one_mul] using Nat.mul_le_mul_right m h
  induction cm with
  | ret e => intro B ρ hρ hR hB; exact hec e B ρ hρ (by simp only [Comp.cost] at hB; bound_solve) hR
  | bind c k ihc ihk =>
    intro B ρ hρ ⟨hR1, hR2⟩ hB; simp only [exactX, compSum]
    simp only [Comp.nq, Comp.cost, Comp.queries, Nat.add_mul] at hB
    refine Nat.add_le_add (ihc B ρ hρ hR1 (by simp only [Comp.nq]; bound_solve)) (csSup_le' ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact ihk (B + c.cost + c.nq * aB) _
      (Env.fits_cons (Comp.fits_gsupp hO hS A aB hA c B ρ hρ x hx) (Env.fits_mono (by bound_solve) ρ hρ))
      (hR2 x hx) (by simp only [Comp.nq]; bound_solve)
  | ite b c d ihc ihd =>
    intro B ρ hρ ⟨hRb, hRc, hRd⟩ hB; simp only [exactX, compSum]
    have hb := hec b B ρ hρ (by simp only [Comp.cost] at hB; bound_solve) hRb
    have hq1 := Nat.mul_le_mul_right aB (le_max_left c.nq d.nq)
    have hq2 := Nat.mul_le_mul_right aB (le_max_right c.nq d.nq)
    simp only [Comp.nq, Comp.cost, Comp.queries] at hB hq1 hq2 ⊢
    split
    · next hbt => have := ihc B ρ hρ (hRc hbt) (by simp only [Comp.nq]; bound_solve); bound_solve
    · next hbf => have := ihd B ρ hρ (hRd (by simpa using hbf)) (by simp only [Comp.nq]; bound_solve); bound_solve
  | caseOpt e n s ihn ihs =>
    intro B ρ hρ ⟨hRe, hR⟩ hB; simp only [exactX, compSum]
    have he := hec e B ρ hρ (by simp only [Comp.cost] at hB; bound_solve) hRe
    have hfe := Expr.fits_eval hO e B ρ hρ
    have hq1 := Nat.mul_le_mul_right aB (le_max_left n.nq s.nq)
    have hq2 := Nat.mul_le_mul_right aB (le_max_right n.nq s.nq)
    simp only [Comp.nq, Comp.cost, Comp.queries] at hB hq1 hq2 ⊢
    revert hR hfe; cases e.eval ρ with
    | none => intro hR _; have := ihn B ρ hρ hR (by simp only [Comp.nq]; bound_solve); simp only [Option.elim]; bound_solve
    | some v =>
      intro hR hfv
      have := ihs (B + e.cost) (.cons v ρ) (Env.fits_cons hfv (Env.fits_mono (by bound_solve) ρ hρ))
        hR (by simp only [Comp.nq]; bound_solve)
      simp only [Option.elim]; bound_solve
  | caseSum e l r ihl ihr =>
    intro B ρ hρ ⟨hRe, hR⟩ hB; simp only [exactX, compSum]
    have he := hec e B ρ hρ (by simp only [Comp.cost] at hB; bound_solve) hRe
    have hfe := Expr.fits_eval hO e B ρ hρ
    have hq1 := Nat.mul_le_mul_right aB (le_max_left l.nq r.nq)
    have hq2 := Nat.mul_le_mul_right aB (le_max_right l.nq r.nq)
    simp only [Comp.nq, Comp.cost, Comp.queries] at hB hq1 hq2 ⊢
    revert hR hfe; cases e.eval ρ with
    | inl a =>
      intro hR hfa
      have := ihl (B + e.cost) (.cons a ρ) (Env.fits_cons hfa (Env.fits_mono (by bound_solve) ρ hρ))
        hR (by simp only [Comp.nq]; bound_solve)
      simp only [Sum.elim]; bound_solve
    | inr b =>
      intro hR hfb
      have := ihr (B + e.cost) (.cons b ρ) (Env.fits_cons hfb (Env.fits_mono (by bound_solve) ρ hρ))
        hR (by simp only [Comp.nq]; bound_solve)
      simp only [Sum.elim]; bound_solve
  | sample s e =>
    intro B ρ hρ hR hB; simp only [exactX, compSum]; simp only [Comp.cost] at hB
    exact Nat.add_le_add (hec e B ρ hρ (by bound_solve) hR)
      (hsc s e ρ hR (Ty.fits_mono (by bound_solve) _ _ (Expr.fits_eval hO e B ρ hρ)))
  | query g e =>
    intro B ρ hρ hR hB; simp only [exactX, compSum]; simp only [Comp.cost] at hB
    exact Nat.add_le_add (hec e B ρ hρ (by bound_solve) hR)
      (hqc g e ρ hR (Ty.fits_mono (by bound_solve) _ _ (Expr.fits_eval hO e B ρ hρ)))
  | iter n e body ih =>
    intro B ρ hρ ⟨hRe, hR⟩ hB; simp only [exactX, compSum]
    refine Nat.add_le_add (hec e B ρ hρ (by simp only [Comp.cost] at hB; bound_solve) hRe)
      (Nat.mul_le_mul_left n (csSup_le' ?_))
    rintro _ ⟨k, hk, a, ha, rfl⟩
    refine ih _ _ (Env.fits_cons (Comp.fits_gsupp hO hS A aB hA (.iter k e body) B ρ hρ a ha)
      (Env.fits_mono (by bound_solve) ρ hρ)) (hR k hk a ha) ?_
    simp only [Comp.nq, Comp.cost, Comp.queries, Nat.mul_assoc] at hB ⊢
    have := iter_arith hk hB; bound_solve
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
    intro B ρ hρ ⟨hRl, hR⟩ hB; simp only [exactX, compSum]
    refine Nat.add_le_add (hec l B ρ hρ (by simp only [Comp.cost] at hB; bound_solve) hRl)
      (sum_take_le K _ _ _ fun x hx => ?_)
    have hK := hKpos hx
    refine ih (B + l.cost) _ (Env.fits_cons ((Expr.fits_eval hO l B ρ hρ).2 x (List.mem_of_mem_take hx))
      (Env.fits_mono (by bound_solve) ρ hρ)) (hR x hx) ?_
    have := h1mul (m := p.cost + 1) hK; have h2 := h1mul (m := p.nq * aB) hK
    simp only [Comp.nq, Comp.cost, Comp.queries, Nat.mul_assoc] at hB h2 ⊢; bound_solve
  | consumeFirstM K l p mk ih =>
    intro B ρ hρ ⟨hRl, hR⟩ hB; simp only [exactX, compSum]
    refine Nat.add_le_add (hec l B ρ hρ (by simp only [Comp.cost] at hB; bound_solve) hRl)
      (sum_take_le K _ _ _ fun x hx => ?_)
    have hK := hKpos hx
    have hρx := Env.fits_cons ((Expr.fits_eval hO l B ρ hρ).2 x (List.mem_of_mem_take hx))
      (Env.fits_mono (by bound_solve) ρ hρ)
    have := h1mul (m := p.cost + mk.cost + 1) hK; have h2 := h1mul (m := p.nq * aB) hK
    simp only [Comp.nq, Comp.cost, Comp.queries, Nat.mul_assoc] at hB h2
    exact Nat.add_le_add (ih (B + l.cost) _ hρx (hR x hx).1 (by simp only [Comp.nq]; bound_solve))
      (hec mk (B + l.cost) _ hρx (by bound_solve) (hR x hx).2)
  | foldM K l z f ih =>
    intro B ρ hρ ⟨hRl, hRz, hR⟩ hB; simp only [exactX, compSum]
    refine Nat.add_le_add (Nat.add_le_add (hec l B ρ hρ (by simp only [Comp.cost] at hB; bound_solve) hRl)
        (hec z B ρ hρ (by simp only [Comp.cost] at hB; bound_solve) hRz))
      (Nat.mul_le_mul_left K (csSup_le' ?_))
    rintro _ ⟨k, hk, x, hx, acc, ha, rfl⟩
    have hfx := (Expr.fits_eval hO l B ρ hρ).2 x (List.mem_of_mem_take hx)
    have hfa := Comp.fits_gsupp hO hS A aB hA (.foldM k l z f) B ρ hρ acc ha
    simp only [Comp.nq, Comp.cost, Comp.queries, Nat.mul_assoc] at hB hfa
    have := iter_arith (c := l.cost + z.cost) hk hB
    exact ih _ _ (Env.fits_cons (Ty.fits_mono (by bound_solve) _ _ hfx)
      (Env.fits_cons hfa (Env.fits_mono (by bound_solve) ρ hρ))) (hR k hk x hx acc ha)
      (by simp only [Comp.nq]; bound_solve)

private theorem foldrX_eq {α β : Type} (f : α → β → β) (g : α → β → Nat) :
    ∀ (l : List α) (z : β),
      Computational.Proofs.WordRAM.Compile.ExprCompile.foldrX f g l z =
        Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX f g l z
  | [], _ => rfl
  | _ :: xs, z => by
    simp only [Computational.Proofs.WordRAM.Compile.ExprCompile.foldrX,
      Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX, foldrX_eq f g xs z]

theorem exprExtra_eq_exprWork (E : ExtCode O) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ ρ : Env Γ, exprExtra E e ρ = exprWork E.opX e ρ := by
  induction e <;> intro ρ <;>
    simp only [exprExtra, exprWork, Computational.Proofs.WordRAM.Compile.ExprCompile.loopX,
      Computational.Proofs.ReductionDsl.CostAlg.Work.loopX, foldrX_eq, *]

theorem exprOps_true {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    Computational.Proofs.ReductionDsl.CostAlg.Work.ExprOps (fun _ => True) e := by
  induction e <;> simp_all only [Computational.Proofs.ReductionDsl.CostAlg.Work.ExprOps, and_self]

end Computational.Proofs.WordRAM.Compile.CompXBExact
