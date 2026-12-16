/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.CostAlg.CompSites  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Size  -- proof-setup: allow-public-import

/-!
# G2 (expression level): charged operator calls are `IoCapped` on width-bounded environments

Supplies the run-fit obligation `ExprCalls (IoCapped W) e ρ` (`exprCalls_ioCapped`,
`compExprs_ioCapped`) and width-doubling helpers (`timeBudget_two_mul_le`, `runWidth_double`).
-/
open ReductionDsl (Comp Env Expr Iface Ops OpsSizeHonest Sig SigIoCapSound Ty bits timeBudget)

public section

namespace Computational.Proofs.ReductionDsl.CostAlg.RunCalls

open Computational.Proofs.ReductionDsl.CostAlg.CompSites (CompExprs)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (capW ExprCalls foldrAll foldrAll_imp
  IoCapped)

set_option autoImplicit false

open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface timeBudget SigIoCapSound OpsSizeHonest bits
  Env.Fits Env.fits_cons Env.fits_mono Env.fits_get Ty.fits_mono)

variable {S : Sig} {O : Ops S}

theorem sum_map_le_length_mul {α : Type} (f : α → ℕ) (c : ℕ) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ c) → (l.map f).sum ≤ l.length * c
  | [], _ => by simp
  | x :: l, h => by
    have := h x (by simp)
    have := sum_map_le_length_mul f c l (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

/-- Static I/O cap soundness for values: `Ty.Fits W v → Ty.io v ≤ Ty.ioCap W`. -/
theorem io_le_ioCap (hS : SigIoCapSound S) (W : ℕ) :
    ∀ (t : Ty S) (v : t.denote), t.Fits W v → t.io v ≤ t.ioCap W
  | .base b, x, h => hS b x W h
  | .unit, _, _ | .bool, _, _ => le_rfl
  | .nat, n, h => by
    have := Nat.div_le_div_right (c := 256) h; simp only [ReductionDsl.Ty.io, ReductionDsl.Ty.ioCap]; omega
  | .opt _, none, _ | .tbl _, _, _ => by simp only [ReductionDsl.Ty.io, ReductionDsl.Ty.ioCap]; omega
  | .opt t, some a, h => by
    have := io_le_ioCap hS W t a h; simp only [ReductionDsl.Ty.io, ReductionDsl.Ty.ioCap]; omega
  | .prod t u, x, h => by
    have := io_le_ioCap hS W t x.1 h.1; have := io_le_ioCap hS W u x.2 h.2
    simp only [ReductionDsl.Ty.io, ReductionDsl.Ty.ioCap]; omega
  | .sum t u, .inl a, h => by
    have := io_le_ioCap hS W t a h; have := le_max_left (t.ioCap W) (u.ioCap W)
    simp only [ReductionDsl.Ty.io, ReductionDsl.Ty.ioCap]; omega
  | .sum t u, .inr b, h => by
    have := io_le_ioCap hS W u b h; have := le_max_right (t.ioCap W) (u.ioCap W)
    simp only [ReductionDsl.Ty.io, ReductionDsl.Ty.ioCap]; omega
  | .list t, l, h => by
    have := sum_map_le_length_mul t.io (t.ioCap W) l (fun x hx => io_le_ioCap hS W t x (h.2 x hx))
    have := Nat.mul_le_mul_right (t.ioCap W) h.1
    simp only [ReductionDsl.Ty.io, ReductionDsl.Ty.ioCap]; omega

/-- The argument and the result of the call `O.eval o x` both fit `W`. -/
@[expose] def CallFits (W : ℕ) (o : O.Op) (x : (O.dom o).denote) : Prop :=
  (O.dom o).Fits W x ∧ (O.cod o).Fits W (O.eval o x)

theorem CallFits.mono {W W' : ℕ} (h : W ≤ W') {o : O.Op} {x : (O.dom o).denote}
    (hc : CallFits W o x) : CallFits W' o x :=
  ⟨ReductionDsl.Ty.fits_mono h _ _ hc.1, ReductionDsl.Ty.fits_mono h _ _ hc.2⟩

theorem CallFits.ioCapped (hS : SigIoCapSound S) {W : ℕ} {o : O.Op} {x : (O.dom o).denote}
    (hc : CallFits W o x) : IoCapped W o x := by
  have := io_le_ioCap hS W _ _ hc.1; have := io_le_ioCap hS W _ _ hc.2
  simp only [IoCapped, capW, ReductionDsl.Ops.ioW]; omega

theorem ExprCalls.callFits_mono {W W' : ℕ} (h : W ≤ W') {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (ρ : Env Γ) (hc : ExprCalls (CallFits W) e ρ) :
    ExprCalls (CallFits W') e ρ :=
  ExprCalls.imp (fun _ _ => CallFits.mono h) e ρ hc

/-- Accumulator invariant for `foldrAll`, mirroring `ReductionDsl.foldr_fits`. -/
theorem foldrAll_of_fits {α β : Type} (P : ℕ → β → Prop) (Q : α → Prop) (D : ℕ)
    (f : α → β → β) (R : ℕ → α → β → Prop)
    (hf : ∀ A x b, Q x → P A b → P (A + D) (f x b) ∧ R A x b) :
    ∀ (l : List α) (A : ℕ) (z : β), (∀ x ∈ l, Q x) → P A z →
      P (A + l.length * D) (l.foldr f z) ∧
        foldrAll f (fun x acc => ∃ A', A' + D ≤ A + l.length * D ∧ R A' x acc) l z
  | [], A, z, _, hz => ⟨by simpa using hz, trivial⟩
  | x :: l, A, z, hl, hz => by
    obtain ⟨ih1, ih2⟩ := foldrAll_of_fits P Q D f R hf l A z (fun y hy => hl y (by simp [hy])) hz
    obtain ⟨h1, h2⟩ := hf _ x _ (hl x (by simp)) ih1
    have hring : A + (l.length + 1) * D = A + l.length * D + D := by ring
    refine ⟨by simp only [List.foldr_cons, List.length_cons]; rwa [hring],
      ⟨⟨_, by simp only [List.length_cons]; omega, h2⟩,
        foldrAll_imp f (fun _ _ ⟨A', hA', hR⟩ => ⟨A', by simp only [List.length_cons]; omega, hR⟩) l z ih2⟩⟩

/-- Every call charged by `exprWork _ e ρ` fits `B + e.cost` when `ρ` fits `B`. -/
theorem exprCalls_callFits (hO : OpsSizeHonest O) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : ∀ (B : ℕ) (ρ : Env Γ),
      ReductionDsl.Env.Fits B ρ → ExprCalls (CallFits (B + e.cost)) e ρ := by
  induction e with
  | var | unit | bool | nat | none | nil => intros; trivial
  | op o a iha =>
    intro B ρ hρ; have ha := _root_.ReductionDsl.Expr.fits_eval hO a B ρ hρ
    exact ⟨ExprCalls.callFits_mono (by simp only [ReductionDsl.Expr.cost]; omega) a ρ (iha B ρ hρ),
      ReductionDsl.Ty.fits_mono (by simp only [ReductionDsl.Expr.cost]; omega) _ _ ha,
      ReductionDsl.Ty.fits_mono (by simp only [ReductionDsl.Expr.cost]; omega) _ _ (hO o _ _ ha)⟩
  | letE a b iha ihb =>
    intro B ρ hρ; have ha := _root_.ReductionDsl.Expr.fits_eval hO a B ρ hρ
    exact ⟨ExprCalls.callFits_mono (by simp only [ReductionDsl.Expr.cost]; omega) a ρ (iha B ρ hρ),
      ExprCalls.callFits_mono (by simp only [ReductionDsl.Expr.cost]; omega) b _
        (ihb _ _ (Env.fits_cons ha (Env.fits_mono (by omega) ρ hρ)))⟩
  | caseOpt e n s ihe ihn ihs =>
    intro B ρ hρ; have he := _root_.ReductionDsl.Expr.fits_eval hO e B ρ hρ
    refine ⟨ExprCalls.callFits_mono (by simp only [ReductionDsl.Expr.cost]; omega) e ρ (ihe B ρ hρ), ?_⟩
    revert he
    cases e.eval ρ with
    | none => intro _; exact ExprCalls.callFits_mono (by simp only [ReductionDsl.Expr.cost]; omega) n ρ (ihn B ρ hρ)
    | some v =>
      intro he; exact ExprCalls.callFits_mono (by simp only [ReductionDsl.Expr.cost]; omega) s _
        (ihs _ _ (Env.fits_cons he (Env.fits_mono (by omega) ρ hρ)))
  | caseSum e l r ihe ihl ihr =>
    intro B ρ hρ; have he := _root_.ReductionDsl.Expr.fits_eval hO e B ρ hρ
    refine ⟨ExprCalls.callFits_mono (by simp only [ReductionDsl.Expr.cost]; omega) e ρ (ihe B ρ hρ), ?_⟩
    revert he
    cases e.eval ρ with
    | inl v =>
      intro he; exact ExprCalls.callFits_mono (by simp only [ReductionDsl.Expr.cost]; omega) l _
        (ihl _ _ (Env.fits_cons he (Env.fits_mono (by omega) ρ hρ)))
    | inr v =>
      intro he; exact ExprCalls.callFits_mono (by simp only [ReductionDsl.Expr.cost]; omega) r _
        (ihr _ _ (Env.fits_cons he (Env.fits_mono (by omega) ρ hρ)))
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
    intro B ρ hρ; have hl := _root_.ReductionDsl.Expr.fits_eval hO l B ρ hρ
    refine ⟨ExprCalls.callFits_mono (by simp only [ReductionDsl.Expr.cost]; omega) l ρ (ihl B ρ hρ), fun x hx => ?_⟩
    have hK1 : 1 ≤ K := by cases K with | zero => simp at hx | succ => omega
    have := Nat.le_mul_of_pos_left (p.cost + 1) hK1
    exact ExprCalls.callFits_mono (by simp only [ReductionDsl.Expr.cost]; omega) p _
      (ihp _ _ (Env.fits_cons (hl.2 x (List.mem_of_mem_take hx)) (Env.fits_mono (by omega) ρ hρ)))
  | foldrB K l z f ihl ihz ihf =>
    intro B ρ hρ
    have hl := _root_.ReductionDsl.Expr.fits_eval hO l B ρ hρ
    have hz := _root_.ReductionDsl.Expr.fits_eval hO z B ρ hρ
    refine ⟨ExprCalls.callFits_mono (by simp only [ReductionDsl.Expr.cost]; omega) l ρ (ihl B ρ hρ),
      ExprCalls.callFits_mono (by simp only [ReductionDsl.Expr.cost]; omega) z ρ (ihz B ρ hρ), ?_⟩
    have key := foldrAll_of_fits (fun A b => B + l.cost ≤ A ∧ ReductionDsl.Ty.Fits A _ b)
      (fun x => ReductionDsl.Ty.Fits (B + l.cost) _ x) (f.cost + 1)
      (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (fun A x acc => ExprCalls (CallFits (A + f.cost)) f (.cons x (.cons acc ρ)))
      (fun A x b hx hb =>
        let henv : Env.Fits A (.cons x (.cons b ρ)) :=
          Env.fits_cons (Ty.fits_mono hb.1 _ _ hx) (Env.fits_cons hb.2 (Env.fits_mono (by omega) ρ hρ))
        ⟨⟨by omega, Ty.fits_mono (by omega) _ _ (_root_.ReductionDsl.Expr.fits_eval hO f A _ henv)⟩,
          ihf A _ henv⟩)
      ((l.eval ρ).take K) (B + l.cost + z.cost) (z.eval ρ)
      (fun x hx => hl.2 x (List.mem_of_mem_take hx)) ⟨by omega, Ty.fits_mono (by omega) _ _ hz⟩
    refine foldrAll_imp _ (fun _ _ ⟨A', hA', hR⟩ => ExprCalls.callFits_mono ?_ f _ hR) _ _ key.2
    have := Nat.mul_le_mul_right (f.cost + 1) (List.length_take_le K (l.eval ρ))
    simp only [ReductionDsl.Expr.cost]; omega
  | _ =>
    intro B ρ hρ; dsimp only [ExprCalls]; repeat' constructor
    all_goals
      refine ExprCalls.callFits_mono ?_ _ ρ (by solve_by_elim)
      simp only [ReductionDsl.Expr.cost]; omega

/-- G2 (expression level): charged calls are `IoCapped W` for every `W ≥ B + e.cost`. -/
theorem exprCalls_ioCapped (hS : SigIoCapSound S) (hO : OpsSizeHonest O) {Γ : List (Ty S)}
    {t : Ty S} (e : Expr O Γ t) {B W : ℕ} (hW : B + e.cost ≤ W) (ρ : Env Γ) (hρ : Env.Fits B ρ) :
    ExprCalls (IoCapped W) e ρ :=
  ExprCalls.imp (fun _ _ hc => (CallFits.mono hW hc).ioCapped hS) e ρ (exprCalls_callFits hO e B ρ hρ)

section CompLevel

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem compExprs_of_forall {Pe : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Prop}
    (h : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), Pe e) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), CompExprs Pe c := by
  intro Γ t c; induction c <;> simp_all [CompExprs]

/-- G2 (Comp level): every expression site of `c` charges only `IoCapped W` calls for `W ≥ W0 + e.cost`. -/
theorem compExprs_ioCapped (hS : SigIoCapSound S) (hO : OpsSizeHonest O) (W0 : ℕ)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    CompExprs (fun e => ∀ W, W0 + e.cost ≤ W → ∀ ρ, Env.Fits W0 ρ → ExprCalls (IoCapped W) e ρ) c :=
  compExprs_of_forall (fun e _ hW ρ hρ => exprCalls_ioCapped hS hO e hW ρ hρ) c

end CompLevel

/-- Width doubling costs a factor of at most `16` in `timeBudget`. -/
theorem timeBudget_two_mul_le (c W : ℕ) : timeBudget c (2 * W) ≤ 16 * timeBudget c W := by
  have h : (2 * W + 1) ^ 4 ≤ 16 * (W + 1) ^ 4 := by
    calc (2 * W + 1) ^ 4 ≤ (2 * (W + 1)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ = 16 * (W + 1) ^ 4 := by ring
  unfold timeBudget
  calc c * 2 ^ 12 * (2 * W + 1) ^ 4 ≤ c * 2 ^ 12 * (16 * (W + 1) ^ 4) := Nat.mul_le_mul_left _ h
    _ = 16 * (c * 2 ^ 12 * (W + 1) ^ 4) := by ring

/-- The headline run width at `2B+1` is twice the run width at `B`. -/
theorem runWidth_double (c q B : ℕ) :
    2 * (c + q + 1) * ((2 * B + 1) + 1) = 2 * (2 * (c + q + 1) * (B + 1)) := by ring

end Computational.Proofs.ReductionDsl.CostAlg.RunCalls
