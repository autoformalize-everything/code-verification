/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.CostAlg.CompSites  -- proof-setup: allow-public-import

/-!
# Per-sort-width honest site weights (`CompSitesV`, pin7 part (a))

Introduces `Ty.ioCapV`, `capWV`, `CallFitsV`, `opCharge`, `SiteW.ioSitesV`, `SiteW.honestV`, and
bounds dynamic expression work against `SiteW.honestV` (`exprWork_le_honestSitesV`).
-/
open Computational.Proofs.ReductionDsl.CostAlg.CompSites.SiteW (add costSites smul)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty)

public section

namespace Computational.Proofs.ReductionDsl.CostAlg.CompSitesV

open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum compSum_add_le
  compSum_costSites_le compSum_smul SiteW)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls foldrAll_imp foldrX_mono
  loopX_mono)
open Computational.Proofs.ReductionDsl.CostAlg.OpTableHonest (exprIO exprWork_le_honest
  OpTableOKHonestOn)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork foldrX_le_mul loopX
  loopX_le_mul)

set_option autoImplicit false

open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open OracleSpec

variable {S : Sig} {O : Ops S}

/-- `Ty.ioCap` with base caps at `Wb`, `.nat` caps at `Wn` and list lengths at `Wl`. -/
@[expose] def Ty.ioCapV (Wb Wn Wl : ℕ) : Ty S → ℕ
  | .base b => S.ioCap b Wb
  | .unit | .bool => 1
  | .nat => Wn / 256 + 1
  | .opt t => Ty.ioCapV Wb Wn Wl t + 1
  | .prod t u => Ty.ioCapV Wb Wn Wl t + Ty.ioCapV Wb Wn Wl u + 1
  | .sum t u => max (Ty.ioCapV Wb Wn Wl t) (Ty.ioCapV Wb Wn Wl u) + 1
  | .list t => Wl * Ty.ioCapV Wb Wn Wl t + 1
  | .tbl _ => 0

/-- Per-op static cap at the three widths. -/
@[expose] def capWV (Wb Wn Wl : ℕ) (o : O.Op) : ℕ :=
  Ty.ioCapV Wb Wn Wl (O.dom o) + Ty.ioCapV Wb Wn Wl (O.cod o)

/-- The call `O.eval o x` moves at most its per-sort-width cap of I/O words. -/
@[expose] def CallFitsV (Wb Wn Wl : ℕ) (o : O.Op) (x : (O.dom o).denote) : Prop :=
  O.ioW o x ≤ capWV Wb Wn Wl o

/-- Static sum of a per-op weight `cw` over the operator sites of `e`. -/
@[expose] def opCharge (cw : O.Op → ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .op o a => opCharge cw a + cw o
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => opCharge cw a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b => opCharge cw a + opCharge cw b
  | _, _, .tset m i a => opCharge cw m + opCharge cw i + opCharge cw a
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
    opCharge cw c + max (opCharge cw a) (opCharge cw b)
  | _, _, .findB K l q | _, _, .anyB K l q | _, _, .mapB K l q =>
    opCharge cw l + K * opCharge cw q
  | _, _, .foldrB K l z f => opCharge cw l + opCharge cw z + K * opCharge cw f

/-- Dynamic work against the operator-site sum. -/
theorem exprWork_le_opCharge {f : (o : O.Op) → (O.dom o).denote → ℕ} {cw : O.Op → ℕ} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ),
      ExprCalls (fun o x => f o x ≤ cw o) e ρ → exprWork f e ρ ≤ opCharge cw e := by
  intro Γ t e
  induction e with
  | var | unit | bool | nat | none | nil => intro _ _; exact Nat.zero_le _
  | op _ a iha => intro ρ hc; have := iha ρ hc.1; have := hc.2; simp only [exprWork, opCharge]; omega
  | letE a b iha ihb =>
    intro ρ hc; have := iha ρ hc.1; have := ihb _ hc.2; simp only [exprWork, opCharge]; omega
  | caseOpt e n s ihe ihn ihs =>
    intro ρ hc; have := ihe ρ hc.1; have h2 := hc.2; simp only [exprWork, opCharge]; revert h2
    cases e.eval ρ with
    | none => intro h2; have := ihn ρ h2; simp only [Option.elim]; omega
    | some v => intro h2; have := ihs (.cons v ρ) h2; simp only [Option.elim]; omega
  | caseSum e l r ihe ihl ihr =>
    intro ρ hc; have := ihe ρ hc.1; have h2 := hc.2; simp only [exprWork, opCharge]; revert h2
    cases e.eval ρ with
    | inl v => intro h2; have := ihl (.cons v ρ) h2; simp only [Sum.elim_inl]; omega
    | inr v => intro h2; have := ihr (.cons v ρ) h2; simp only [Sum.elim_inr]; omega
  | findB K l q ihl ihq | anyB K l q ihl ihq | mapB K l q ihl ihq =>
    intro ρ hc; have := ihl ρ hc.1
    have := (loopX_mono K (l.eval ρ) (g := fun _ => opCharge cw q)
      (fun x hx => ihq _ (hc.2 x hx))).trans (loopX_le_mul K _ (l.eval ρ) (fun _ => le_rfl))
    simp only [exprWork, opCharge]; omega
  | foldrB K l z fb ihl ihz ihf =>
    intro ρ hc; have := ihl ρ hc.1; have := ihz ρ hc.2.1
    have := (foldrX_mono (fun x acc => fb.eval (.cons x (.cons acc ρ)))
      (h := fun _ _ => opCharge cw fb) ((l.eval ρ).take K) (z.eval ρ)
      (foldrAll_imp _ (fun _ _ h => ihf _ h) _ _ hc.2.2)).trans
      (foldrX_le_mul _ K (opCharge cw fb) (l.eval ρ) (z.eval ρ) (fun _ _ => le_rfl))
    simp only [exprWork, opCharge]; omega
  | _ =>
    intro ρ hc; simp only [exprWork, opCharge]
    first
    | (have := ‹∀ _, _ → _› ρ hc; omega)
    | (have := ‹∀ _, _ → _› ρ hc.1; have := ‹∀ _, _ → _› ρ hc.2; omega)
    | (rename_i iha ihb ihc; have := iha ρ hc.1; have := ihb ρ hc.2.1; have := ihc ρ hc.2.2; omega)

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

namespace SiteW

/-- Static I/O weights at the three widths. -/
@[expose] def ioSitesV (Wb Wn Wl : ℕ) : SiteW O I :=
  ⟨fun e => opCharge (capWV Wb Wn Wl) e,
    fun s => Ty.ioCapV Wb Wn Wl (I.smp.sDom s) + Ty.ioCapV Wb Wn Wl (I.smp.sTy s),
    fun g => Ty.ioCapV Wb Wn Wl (I.dom g) + Ty.ioCapV Wb Wn Wl (I.cod g)⟩

/-- Honest per-sort-width site weights at slope `κ`. -/
@[expose] def honestV (κ Wb Wn Wl : ℕ) : SiteW O I := smul κ (add costSites (ioSitesV Wb Wn Wl))

end SiteW

/-- Honest per-sort-width site sum split into step-cost and I/O parts. -/
theorem compSum_honestV_le (κ Wb Wn Wl : ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compSum (SiteW.honestV κ Wb Wn Wl) c ≤
      κ * (c.cost + compSum (SiteW.ioSitesV (O := O) (I := I) Wb Wn Wl) c) := by
  unfold SiteW.honestV; rw [compSum_smul]
  apply Nat.mul_le_mul_left
  have := compSum_add_le SiteW.costSites (SiteW.ioSitesV Wb Wn Wl) c
  have := compSum_costSites_le c
  omega

/-- Generalized `exprWork_le_honestSites` at per-sort widths. -/
theorem exprWork_le_honestSitesV {opX : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop}
    {κop κ : ℕ} (h : OpTableOKHonestOn opX P κop) (hκ : κop ≤ κ) (Wb Wn Wl : ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : ExprOps P e) (ρ : Env Γ)
    (hc : ExprCalls (CallFitsV Wb Wn Wl) e ρ) :
    exprWork opX e ρ ≤ (SiteW.honestV (I := I) κ Wb Wn Wl).e e := by
  have h1 := exprWork_le_honest h e he ρ; dsimp only [exprIO] at h1
  have h2 := Nat.mul_le_mul_left κop (exprWork_le_opCharge e ρ hc)
  have h3 : κop * e.cost + κop * opCharge (capWV Wb Wn Wl) e ≤
      κ * (e.cost + opCharge (capWV Wb Wn Wl) e) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_right _ hκ
  change exprWork opX e ρ ≤ κ * (e.cost + opCharge (capWV Wb Wn Wl) e)
  omega

end Computational.Proofs.ReductionDsl.CostAlg.CompSitesV
