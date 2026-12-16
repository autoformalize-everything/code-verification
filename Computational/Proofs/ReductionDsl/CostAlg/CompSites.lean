/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.CostAlg.IoWork  -- proof-setup: allow-public-import

/-!
# G3 (Comp / reduction level): static per-site work against `totalCost + ioTotal`

Defines `SiteW`, `CompExprs`, `compSum`, `redSum`, and proves `compSum_honest_le`,
`exprWork_le_honestSites`, `redSum_honest_le`, and `redSum_le_timeBudget`.
-/
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty timeBudget)

public section

namespace Computational.Proofs.ReductionDsl.CostAlg.CompSites

open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls exprWork_le_honest_static IoCapped)
open Computational.Proofs.ReductionDsl.CostAlg.OpTableHonest (OpTableOKHonestOn)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork)

set_option autoImplicit false

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface GameCodec CostedReduction timeBudget)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Static per-site weights: expression sites, sampler sites, query sites. -/
structure SiteW (O : Ops S) (I : Iface S T) where
  e : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  s : I.smp.Samp → ℕ
  q : I.Tag → ℕ

namespace SiteW

/-- Step-cost weights (`Expr.cost`, `sCost`, `qCost`). -/
@[expose] def costSites : SiteW O I := ⟨fun e => e.cost, I.smp.sCost, I.qCost⟩

/-- Static I/O-cap weights at width `W` (`Expr.ioCharge W` and the sampler/query type caps). -/
@[expose] def ioSites (W : ℕ) : SiteW O I :=
  ⟨fun e => e.ioCharge W, fun s => (I.smp.sDom s).ioCap W + (I.smp.sTy s).ioCap W,
    fun g => (I.dom g).ioCap W + (I.cod g).ioCap W⟩

theorem costSites_e {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (costSites : SiteW O I).e e = e.cost := rfl
theorem costSites_s (x : I.smp.Samp) : (costSites : SiteW O I).s x = I.smp.sCost x := rfl
theorem costSites_q (g : I.Tag) : (costSites : SiteW O I).q g = I.qCost g := rfl

@[expose] def add (w₁ w₂ : SiteW O I) : SiteW O I :=
  ⟨fun e => w₁.e e + w₂.e e, fun s => w₁.s s + w₂.s s, fun g => w₁.q g + w₂.q g⟩

@[expose] def smul (κ : ℕ) (w : SiteW O I) : SiteW O I :=
  ⟨fun e => κ * w.e e, fun s => κ * w.s s, fun g => κ * w.q g⟩

/-- Honest site weights at slope `κ` and width `W`. -/
@[expose] def honest (κ W : ℕ) : SiteW O I := smul κ (add costSites (ioSites W))

section rflLemmas
variable (w₁ w₂ w : SiteW O I) (κ : ℕ) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
  (x : I.smp.Samp) (g : I.Tag)
theorem add_e : (add w₁ w₂).e e = w₁.e e + w₂.e e := rfl
theorem add_s : (add w₁ w₂).s x = w₁.s x + w₂.s x := rfl
theorem add_q : (add w₁ w₂).q g = w₁.q g + w₂.q g := rfl
theorem smul_e : (smul κ w).e e = κ * w.e e := rfl
theorem smul_s : (smul κ w).s x = κ * w.s x := rfl
theorem smul_q : (smul κ w).q g = κ * w.q g := rfl
end rflLemmas

end SiteW

/-- Every expression site of `c` satisfies `Pe`. -/
@[expose] def CompExprs (Pe : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Prop) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => Pe e
  | _, _, .bind c k => CompExprs Pe c ∧ CompExprs Pe k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    Pe b ∧ CompExprs Pe c ∧ CompExprs Pe d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
    Pe e ∧ CompExprs Pe b
  | _, _, .consumeFirstM _ l p mk => Pe l ∧ CompExprs Pe p ∧ Pe mk
  | _, _, .foldM _ l z f => Pe l ∧ Pe z ∧ CompExprs Pe f

/-- Static per-site sum over `c` (shape of `Comp.cost` / `Comp.ioCharge`). -/
@[expose] def compSum (w : SiteW O I) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => w.e e
  | _, _, .bind c k => compSum w c + compSum w k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    w.e b + max (compSum w c) (compSum w d)
  | _, _, .sample s e => w.e e + w.s s
  | _, _, .query g e => w.e e + w.q g
  | _, _, .iter K l p | _, _, .findM K l p | _, _, .anyM K l p | _, _, .mapM K l p =>
    w.e l + K * compSum w p
  | _, _, .consumeFirstM K l p mk => w.e l + K * (compSum w p + w.e mk)
  | _, _, .foldM K l z f => w.e l + w.e z + K * compSum w f

/-- At the static I/O-cap weights, `compSum` is exactly the trusted `Comp.ioCharge W`. -/
theorem compSum_ioSites (W : ℕ) : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
    compSum (SiteW.ioSites W) c = c.ioCharge W := by
  intro Γ t c
  induction c <;> simp only [compSum, ReductionDsl.Comp.ioCharge, *] <;>
    simp [SiteW.ioSites, Nat.add_assoc]

/-- At the step-cost weights, `compSum` is at most the trusted `Comp.cost`. -/
theorem compSum_costSites_le : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
    compSum SiteW.costSites c ≤ c.cost := by
  intro Γ t c
  induction c with
  | iter K _ p ih | findM K _ p ih | anyM K _ p ih | mapM K _ p ih | foldM K _ _ p ih =>
    have := Nat.mul_le_mul_left K (le_trans ih (Nat.le_add_right _ 1))
    simp only [compSum, ReductionDsl.Comp.cost, SiteW.costSites_e]; omega
  | consumeFirstM K _ p mk ih =>
    have := Nat.mul_le_mul_left K (show compSum SiteW.costSites p + mk.cost ≤ p.cost + mk.cost + 1 by omega)
    simp only [compSum, ReductionDsl.Comp.cost, SiteW.costSites_e]; omega
  | _ =>
    simp only [compSum, ReductionDsl.Comp.cost, SiteW.costSites_e, SiteW.costSites_s, SiteW.costSites_q]
    omega

theorem compSum_add_le (w₁ w₂ : SiteW O I) : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
    compSum (SiteW.add w₁ w₂) c ≤ compSum w₁ c + compSum w₂ c := by
  intro Γ t c
  induction c with
  | iter K _ p ih | findM K _ p ih | anyM K _ p ih | mapM K _ p ih | foldM K _ _ p ih =>
    have h := Nat.mul_le_mul_left K ih; rw [Nat.mul_add] at h
    simp only [compSum, SiteW.add_e]; omega
  | consumeFirstM K _ p mk ih =>
    have h := Nat.mul_le_mul_left K (Nat.add_le_add_right ih ((SiteW.add w₁ w₂).e mk))
    simp only [SiteW.add_e, Nat.mul_add] at h
    simp only [compSum, SiteW.add_e, Nat.mul_add]; omega
  | _ =>
    simp only [compSum, SiteW.add_e, SiteW.add_s, SiteW.add_q]; omega

theorem compSum_smul (κ : ℕ) (w : SiteW O I) : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
    compSum (SiteW.smul κ w) c = κ * compSum w c := by
  intro Γ t c
  induction c with
  | iter K _ _ ih | findM K _ _ ih | anyM K _ _ ih | mapM K _ _ ih
  | consumeFirstM K _ _ _ ih | foldM K _ _ _ ih =>
    simp only [compSum, SiteW.smul_e, ih, Nat.mul_add, Nat.mul_left_comm K κ]
  | _ =>
    simp only [compSum, SiteW.smul_e, SiteW.smul_s, SiteW.smul_q, Nat.mul_add, Nat.mul_max_mul_left, *]

/-- Honest site sum: `compSum (honest κ W) c ≤ κ * (c.cost + c.ioCharge W)`. -/
theorem compSum_honest_le (κ W : ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compSum (SiteW.honest κ W) c ≤ κ * (c.cost + c.ioCharge W) := by
  unfold SiteW.honest; rw [compSum_smul]
  apply Nat.mul_le_mul_left
  have := compSum_add_le SiteW.costSites (SiteW.ioSites W) c
  have := compSum_costSites_le c
  have := compSum_ioSites W c
  omega

/-- Honest expression site weight dominates dynamic `exprWork` on `IoCapped W` environments. -/
theorem exprWork_le_honestSites {opX : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop}
    {κop κ : ℕ} (h : OpTableOKHonestOn opX P κop) (hκ : κop ≤ κ) (W : ℕ) {Γ : List (Ty S)}
    {t : Ty S} (e : Expr O Γ t) (he : ExprOps P e) (ρ : Env Γ) (hc : ExprCalls (IoCapped W) e ρ) :
    exprWork opX e ρ ≤ (SiteW.honest (I := I) κ W).e e := by
  have h1 := exprWork_le_honest_static h W e he ρ hc
  have h2 : κop * e.cost + κop * e.ioCharge W ≤ κ * (e.cost + e.ioCharge W) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_right _ hκ
  simp only [SiteW.honest, SiteW.smul, SiteW.add, SiteW.costSites, SiteW.ioSites]
  omega

variable {κ' : Type} {G : OracleSpec κ'} {C : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- Reduction-level static sum. -/
@[expose] def redSum (w : SiteW O I) (uW cW : ℕ) (R : CostedReduction O I G C rIn aIn aOut out) (q : ℕ) : ℕ :=
  compSum w R.init + q * max uW (compSum w R.handle + cW) + compSum w R.finish

/-- Reduction-level honest bound. -/
theorem redSum_honest_le (κ W : ℕ) {uW cW : ℕ} (hu : uW ≤ κ * I.uCost)
    (hcW : cW ≤ κ * (C.codecCost + C.Q.ioCap W + C.R.ioCap W))
    (R : CostedReduction O I G C rIn aIn aOut out) (q : ℕ) :
    redSum (SiteW.honest κ W) uW cW R q ≤ κ * (R.totalCost q + R.ioTotal q W) := by
  have hi := compSum_honest_le κ W R.init
  have hh := compSum_honest_le κ W R.handle
  have hf := compSum_honest_le κ W R.finish
  have hmax : max uW (compSum (SiteW.honest κ W) R.handle + cW) ≤
      κ * max I.uCost (R.handle.cost + C.codecCost) +
        κ * (R.handle.ioCharge W + C.Q.ioCap W + C.R.ioCap W) := by
    have := Nat.mul_le_mul_left κ (le_max_left I.uCost (R.handle.cost + C.codecCost))
    have := Nat.mul_le_mul_left κ (le_max_right I.uCost (R.handle.cost + C.codecCost))
    simp only [Nat.mul_add] at hh hcW this ⊢
    exact max_le (by omega) (by omega)
  have hq := Nat.mul_le_mul_left q hmax
  unfold redSum ReductionDsl.CostedReduction.totalCost ReductionDsl.CostedReduction.ioTotal
  simp only [Nat.mul_add] at hi hf hq ⊢
  simp only [Nat.mul_left_comm q κ] at hq
  omega

/-- Under `totalCost q + ioTotal q W ≤ timeBudget c W`, `redSum ≤ κ * timeBudget c W`. -/
theorem redSum_le_timeBudget (κ W c : ℕ) {uW cW : ℕ} (hu : uW ≤ κ * I.uCost)
    (hcW : cW ≤ κ * (C.codecCost + C.Q.ioCap W + C.R.ioCap W))
    (R : CostedReduction O I G C rIn aIn aOut out) (q : ℕ)
    (hB : R.totalCost q + R.ioTotal q W ≤ timeBudget c W) :
    redSum (SiteW.honest κ W) uW cW R q ≤ κ * timeBudget c W :=
  (redSum_honest_le κ W hu hcW R q).trans (Nat.mul_le_mul_left κ hB)

end Computational.Proofs.ReductionDsl.CostAlg.CompSites
