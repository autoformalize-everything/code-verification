/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.ReductionDsl.IoCharge
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.Core

/-!
# ReductionDsl fixed-width I/O-charge bounds

Fixed-width counterpart of `IoCharge` for the headline charge `ioTotalF F` (`Ty.ioCapF`,
`Expr.ioChargeF`, `Comp.ioChargeF`) at time-budget degree `d` (`timeBudgetDeg`).
-/
open ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops Sig TwoStageCostedReduction Ty bits timeBudgetDeg)

public section

namespace Computational.Proofs.ReductionDsl.IoChargeF

variable {S : Sig} {O : Ops S}

/-- Every operator node of `e` satisfies `p`. -/
@[expose] def _root_.ReductionDsl.Expr.allOps (p : O.Op → Bool) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => a.allOps p
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b =>
    a.allOps p && b.allOps p
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .foldrB _ c a b
  | _, _, .tset c a b => c.allOps p && (a.allOps p && b.allOps p)
  | _, _, .op o a => p o && a.allOps p

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Every operator node of `c` (including those inside its expressions) satisfies `p`. -/
@[expose] def _root_.ReductionDsl.Comp.allOps (p : O.Op → Bool) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => e.allOps p
  | _, _, .bind c k => c.allOps p && k.allOps p
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    b.allOps p && (c.allOps p && d.allOps p)
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
    e.allOps p && b.allOps p
  | _, _, .consumeFirstM _ l q mk => l.allOps p && (q.allOps p && mk.allOps p)
  | _, _, .foldM _ l z f => l.allOps p && (z.allOps p && f.allOps p)

variable {κ : Type} {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out ch rIn2 : Ty S}

/-- Every operator node of a one-stage reduction satisfies `p`. -/
@[expose] def _root_.ReductionDsl.CostedReduction.allOps (R : CostedReduction O I G C rIn aIn aOut out)
    (p : O.Op → Bool) : Bool :=
  R.init.allOps p && (R.handle.allOps p && R.finish.allOps p)

/-- Every operator node of a two-stage reduction satisfies `p`. -/
@[expose] def _root_.ReductionDsl.TwoStageCostedReduction.allOps
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (p : O.Op → Bool) : Bool :=
  R.init.allOps p && (R.handlePre.allOps p && (R.handlePost.allOps p &&
    (R.chDone.allOps p && (R.resume.allOps p && R.finish.allOps p))))

/-- Every operator with `p o = true` has fixed-width I/O caps totalling at most `M * O.cost o`. -/
@[expose] def OpsIoCappedOnF (O : Ops S) (F : ReductionDsl.Ty.Fix S) (W M : ℕ) (p : O.Op → Bool) : Prop :=
  ∀ o, p o = true → (O.dom o).ioCapF F W + (O.cod o).ioCapF F W ≤ M * O.cost o

/-- Every query tag and sampler has fixed-width I/O caps totalling at most `M * (c + 2)`. -/
@[expose] def IfaceIoCappedF (I : Iface S T) (F : ReductionDsl.Ty.Fix S) (W M : ℕ) : Prop :=
  (∀ g, (I.dom g).ioCapF F W + (I.cod g).ioCapF F W ≤ M * (I.qCost g + 2)) ∧
    (∀ s, (I.smp.sDom s).ioCapF F W + (I.smp.sTy s).ioCapF F W ≤ M * (I.smp.sCost s + 2))

/-- Table-level hypotheses for the generic fixed-width I/O-charge bound. -/
structure IoCapHypsF (O : Ops S) (I : Iface S T) (C : GameCodec S G) (F : ReductionDsl.Ty.Fix S) (W M : ℕ)
    (p : O.Op → Bool) : Prop where
  ops : OpsIoCappedOnF O F W M p
  iface : IfaceIoCappedF I F W M
  codecQ : C.Q.ioCapF F W ≤ M
  codecR : C.R.ioCapF F W ≤ M
  width : W + 1 ≤ M

theorem _root_.ReductionDsl.Ty.ioCapF_nat_le (F : ReductionDsl.Ty.Fix S) (W : ℕ) :
    ReductionDsl.Ty.ioCapF F W (.nat : Ty S) ≤ W + 1 := by
  simp only [ReductionDsl.Ty.ioCapF]; split <;> omega

private theorem max_aux {a b x y M : ℕ} (ha : a + 2 * M ≤ 4 * M * x)
    (hb : b + 2 * M ≤ 4 * M * y) : max a b + 2 * M ≤ 4 * M * max x y := by
  have := Nat.mul_le_mul_left (4 * M) (le_max_left x y)
  have := Nat.mul_le_mul_left (4 * M) (le_max_right x y)
  rcases le_total a b with h | h <;> simp only [max_eq_right, max_eq_left, h] <;> omega

private theorem loop_aux {l p lc pc K M : ℕ} (hl : l + 2 * M ≤ 4 * M * lc)
    (hp : p + 2 * M ≤ 4 * M * pc) : l + K * p + 2 * M ≤ 4 * M * (lc + K * (pc + 1) + 1) := by
  have h1 : K * (p + 2 * M) ≤ K * (4 * M * pc) := Nat.mul_le_mul_left _ hp
  have h2 : 4 * M * (lc + K * (pc + 1) + 1) = 4 * M * lc + K * (4 * M * pc) + 4 * M * K + 4 * M := by ring
  have h3 : K * (p + 2 * M) = K * p + 2 * M * K := by ring
  omega

/-- Generic expression bound on used operators: `e.ioChargeF F W + 2 * M ≤ 4 * M * e.cost`. -/
theorem _root_.ReductionDsl.Expr.ioChargeF_le {F : ReductionDsl.Ty.Fix S} {W M : ℕ} {p : O.Op → Bool}
    (hOps : OpsIoCappedOnF O F W M p) (hW : W + 1 ≤ M) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (he : e.allOps p = true) :
    e.ioChargeF F W + 2 * M ≤ 4 * M * e.cost := by
  have hN : ReductionDsl.Ty.ioCapF F W (.nat : Ty S) ≤ M := (ReductionDsl.Ty.ioCapF_nat_le F W).trans hW
  induction e with
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
    simp only [ReductionDsl.Expr.allOps, Bool.and_eq_true] at he
    simp only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost]
    have := ihc he.1; have := max_aux (iha he.2.1) (ihb he.2.2)
    have : 4 * M * (c.cost + max a.cost b.cost + 1) = 4 * M * c.cost + 4 * M * max a.cost b.cost + 4 * M := by ring
    omega
  | op o a iha =>
    simp only [ReductionDsl.Expr.allOps, Bool.and_eq_true] at he
    simp only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost]
    have := iha he.2; have := hOps o he.1
    have : M * O.cost o ≤ 4 * M * O.cost o := Nat.mul_le_mul_right _ (by omega)
    have : 4 * M * (a.cost + O.cost o) = 4 * M * a.cost + 4 * M * O.cost o := by ring
    omega
  | findB K _ _ ihl ihq | anyB K _ _ ihl ihq | mapB K _ _ ihl ihq =>
    simp only [ReductionDsl.Expr.allOps, Bool.and_eq_true] at he
    simpa only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost] using loop_aux (K := K) (ihl he.1) (ihq he.2)
  | foldrB K l z f ihl ihz ihf =>
    simp only [ReductionDsl.Expr.allOps, Bool.and_eq_true] at he
    simp only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost]
    have := loop_aux (K := K) (ihl he.1) (ihf he.2.2); have := ihz he.2.1
    have : 4 * M * (l.cost + z.cost + K * (f.cost + 1) + 1) =
      4 * M * (l.cost + K * (f.cost + 1) + 1) + 4 * M * z.cost := by ring
    omega
  | mulK k a iha | divK k a iha | modK k a iha =>
    simp only [ReductionDsl.Expr.allOps] at he
    simp only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost]
    have := iha he
    have : 4 * M * 1 ≤ 4 * M * bits k := Nat.mul_le_mul_left _ (by simp only [bits]; omega)
    have : 4 * M * (a.cost + bits k) = 4 * M * a.cost + 4 * M * bits k := by ring
    omega
  | nat n =>
    simp only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost]
    have : 4 * M * 1 ≤ 4 * M * bits n := Nat.mul_le_mul_left _ (by simp only [bits]; omega)
    omega
  | _ =>
    simp only [ReductionDsl.Expr.allOps, Bool.and_eq_true] at he
    simp only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost] at *
    first
    | (ring_nf at *; omega)
    | (have := ‹_ → _› he; ring_nf at *; omega)
    | (have := ‹_ → _› he.1; have := ‹_ → _› he.2; ring_nf at *; omega)
    | (rename_i iha ihb ihc; have := iha he.1; have := ihb he.2.1; have := ihc he.2.2; ring_nf at *; omega)

private theorem max_aux' {a b x y M : ℕ} (ha : a ≤ 4 * M * x) (hb : b ≤ 4 * M * y) :
    max a b ≤ 4 * M * max x y :=
  max_le (ha.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
    (hb.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))

private theorem cloop_aux {l p lc pc K M : ℕ} (hl : l ≤ 4 * M * lc) (hp : p ≤ 4 * M * pc) :
    l + K * p ≤ 4 * M * (lc + K * (pc + 1) + 1) := by
  have h1 : K * p ≤ K * (4 * M * pc) := Nat.mul_le_mul_left _ hp
  have h2 : 4 * M * (lc + K * (pc + 1) + 1) = 4 * M * lc + K * (4 * M * pc) + 4 * M * K + 4 * M := by ring
  omega

/-- Generic program bound on used operators: `c.ioChargeF F W ≤ 4 * M * c.cost`. -/
theorem _root_.ReductionDsl.Comp.ioChargeF_le {F : ReductionDsl.Ty.Fix S} {W M : ℕ} {p : O.Op → Bool}
    (hOps : OpsIoCappedOnF O F W M p) (hI : IfaceIoCappedF I F W M) (hW : W + 1 ≤ M)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (hc : c.allOps p = true) :
    c.ioChargeF F W ≤ 4 * M * c.cost := by
  have hE := fun {Γ t} (e : Expr O Γ t) (he : e.allOps p = true) =>
    ReductionDsl.Expr.ioChargeF_le hOps hW e he
  induction c with
  | ret e =>
    simp only [ReductionDsl.Comp.allOps] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := hE e hc; nlinarith
  | bind c k ihc ihk =>
    simp only [ReductionDsl.Comp.allOps, Bool.and_eq_true] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := ihc hc.1; have := ihk hc.2; nlinarith
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    simp only [ReductionDsl.Comp.allOps, Bool.and_eq_true] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := hE b hc.1; have := max_aux' (ihc hc.2.1) (ihd hc.2.2)
    have : 4 * M * (b.cost + max c.cost d.cost + 1) = 4 * M * b.cost + 4 * M * max c.cost d.cost + 4 * M := by ring
    omega
  | sample s e =>
    simp only [ReductionDsl.Comp.allOps] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := hE e hc; have := hI.2 s
    have : M * I.smp.sCost s ≤ 4 * M * I.smp.sCost s := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  | query g e =>
    simp only [ReductionDsl.Comp.allOps] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := hE e hc; have := hI.1 g
    have : M * I.qCost g ≤ 4 * M * I.qCost g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  | iter K e _ ih | findM K e _ ih | anyM K e _ ih | mapM K e _ ih =>
    simp only [ReductionDsl.Comp.allOps, Bool.and_eq_true] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := hE e hc.1; exact cloop_aux (K := K) (by omega) (ih hc.2)
  | consumeFirstM K l q mk ih =>
    simp only [ReductionDsl.Comp.allOps, Bool.and_eq_true] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := hE l hc.1; have := hE mk hc.2.2; have := ih hc.2.1
    exact cloop_aux (K := K) (by omega) (by nlinarith)
  | foldM K l z f ih =>
    simp only [ReductionDsl.Comp.allOps, Bool.and_eq_true] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := hE l hc.1; have := hE z hc.2.1
    have := cloop_aux (K := K) (l := l.ioChargeF F W + z.ioChargeF F W) (lc := l.cost + z.cost)
      (by nlinarith) (ih hc.2.2)
    omega

private theorem step_io_le {M hIo hCost qCap rCap : ℕ} (uC cC : ℕ)
    (hh : hIo ≤ 4 * M * hCost) (h1 : 1 ≤ hCost) (hq : qCap ≤ M) (hr : rCap ≤ M) :
    hIo + qCap + rCap ≤ 6 * M * max uC (hCost + cC) := by
  have hX : hCost ≤ max uC (hCost + cC) := (Nat.le_add_right _ _).trans (le_max_right _ _)
  have := Nat.mul_le_mul_left (6 * M) hX
  have := Nat.mul_le_mul_left (2 * M) h1
  nlinarith

/-- Generic single-stage bound: `ioTotalF F q W ≤ 6 * M * totalCost q`. -/
theorem _root_.ReductionDsl.CostedReduction.ioTotalF_le {F : ReductionDsl.Ty.Fix S} {W M : ℕ} {p : O.Op → Bool}
    (h : IoCapHypsF O I C F W M p) (R : CostedReduction O I G C rIn aIn aOut out)
    (hR : R.allOps p = true) (q : ℕ) :
    R.ioTotalF F q W ≤ 6 * M * R.totalCost q := by
  simp only [ReductionDsl.CostedReduction.allOps, Bool.and_eq_true] at hR
  simp only [ReductionDsl.CostedReduction.ioTotalF, ReductionDsl.CostedReduction.totalCost]
  have hc := fun {Γ t} (c : Comp O I Γ t) (hc : c.allOps p = true) =>
    ReductionDsl.Comp.ioChargeF_le h.ops h.iface h.width c hc
  have hi := hc R.init hR.1; have hf := hc R.finish hR.2.2
  have hq := Nat.mul_le_mul_left q
    (step_io_le I.uCost C.codecCost (hc R.handle hR.2.1) (ReductionDsl.Comp.one_le_cost R.handle) h.codecQ h.codecR)
  nlinarith

/-- Generic two-stage bound: `ioTotalF F q W ≤ 6 * M * totalCost q`. -/
theorem _root_.ReductionDsl.TwoStageCostedReduction.ioTotalF_le {F : ReductionDsl.Ty.Fix S} {W M : ℕ} {p : O.Op → Bool}
    (h : IoCapHypsF O I C F W M p)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (hR : R.allOps p = true) (q : ℕ) :
    R.ioTotalF F q W ≤ 6 * M * R.totalCost q := by
  simp only [ReductionDsl.TwoStageCostedReduction.allOps, Bool.and_eq_true] at hR
  simp only [ReductionDsl.TwoStageCostedReduction.ioTotalF, ReductionDsl.TwoStageCostedReduction.totalCost]
  have hc := fun {Γ t} (c : Comp O I Γ t) (hc : c.allOps p = true) =>
    ReductionDsl.Comp.ioChargeF_le h.ops h.iface h.width c hc
  have hi := hc R.init hR.1; have hf := hc R.finish hR.2.2.2.2.2
  have hH := max_aux' (hc R.handlePre hR.2.1) (hc R.handlePost hR.2.2.1)
  have hD := max_aux' (hc R.chDone hR.2.2.2.1) (hc R.resume hR.2.2.2.2.1)
  have hq := Nat.mul_le_mul_left q (step_io_le I.uCost C.codecCost hH
    ((ReductionDsl.Comp.one_le_cost R.handlePre).trans (le_max_left _ _)) h.codecQ h.codecR)
  have : q * (6 * M * max I.uCost (max R.handlePre.cost R.handlePost.cost + C.codecCost)) =
      6 * M * (q * max I.uCost (max R.handlePre.cost R.handlePost.cost + C.codecCost)) := by ring
  simp only [Nat.mul_add] at hq ⊢
  have := Nat.mul_le_mul_right R.init.cost (show 4 * M ≤ 6 * M by omega)
  have := Nat.mul_le_mul_right R.finish.cost (show 4 * M ≤ 6 * M by omega)
  have := Nat.mul_le_mul_right (max R.chDone.cost R.resume.cost) (show 4 * M ≤ 6 * M by omega)
  omega

/-- Closure at degree `d`. -/
theorem time_le_timeBudgetDeg {cost io c W M d : ℕ} (hc : cost ≤ c) (hio : io ≤ 6 * M * cost)
    (hM : 6 * M + 1 ≤ 2 ^ 12 * (W + 1) ^ d) : cost + io ≤ timeBudgetDeg c d W := by
  unfold timeBudgetDeg
  calc cost + io ≤ (6 * M + 1) * cost := by nlinarith
    _ ≤ (2 ^ 12 * (W + 1) ^ d) * c := Nat.mul_le_mul hM hc
    _ = c * 2 ^ 12 * (W + 1) ^ d := by ring

/-- Single-stage degree-`d` headline time conjunct from the fixed-width table hypotheses. -/
theorem _root_.ReductionDsl.CostedReduction.time_le_timeBudgetDeg {F : ReductionDsl.Ty.Fix S} {W M c d : ℕ} {p : O.Op → Bool}
    (h : IoCapHypsF O I C F W M p) (hM : 6 * M + 1 ≤ 2 ^ 12 * (W + 1) ^ d)
    (R : CostedReduction O I G C rIn aIn aOut out) (hR : R.allOps p = true)
    {q : ℕ} (hc : R.totalCost q ≤ c) :
    R.totalCost q + R.ioTotalF F q W ≤ timeBudgetDeg c d W :=
  Computational.Proofs.ReductionDsl.IoChargeF.time_le_timeBudgetDeg hc (R.ioTotalF_le h hR q) hM

/-- Two-stage degree-`d` headline time conjunct from the fixed-width table hypotheses. -/
theorem _root_.ReductionDsl.TwoStageCostedReduction.time_le_timeBudgetDeg {F : ReductionDsl.Ty.Fix S} {W M c d : ℕ}
    {p : O.Op → Bool} (h : IoCapHypsF O I C F W M p) (hM : 6 * M + 1 ≤ 2 ^ 12 * (W + 1) ^ d)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (hR : R.allOps p = true)
    {q : ℕ} (hc : R.totalCost q ≤ c) :
    R.totalCost q + R.ioTotalF F q W ≤ timeBudgetDeg c d W :=
  Computational.Proofs.ReductionDsl.IoChargeF.time_le_timeBudgetDeg hc (R.ioTotalF_le h hR q) hM

end Computational.Proofs.ReductionDsl.IoChargeF
