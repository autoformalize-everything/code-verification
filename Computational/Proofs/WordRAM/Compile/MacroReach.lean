/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroE2E  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFits  -- proof-setup: allow-public-import

/-! # Fuel-indexed reachability (`FitsReach`) for `Env.Fits` phase bounds (`MacroReach`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.MacroReach

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface GameCodec CostedReduction
  OpsSizeHonest SampSizeHonest Ty.fits_mono)
open Computational.Proofs.ReductionDsl.CostAlg.RedHonest (runWidth)
open Interface (wireEval AnsPred gsupp)
open GsuppFits (Comp.fits_gsupp)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem expr_one_le_cost : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), 1 ≤ e.cost
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .nat n => _root_.ReductionDsl.one_le_bits n
  | _, _, .add a _ | _, _, .sub a _ | _, _, .lt a _ | _, _, .eqN a _
  | _, _, .not a | _, _, .and a _ | _, _, .ite a _ _ | _, _, .pair a _
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .caseOpt a _ _ | _, _, .caseSum a _ _ | _, _, .letE a _ | _, _, .op _ a
  | _, _, .cons a _ | _, _, .len a | _, _, .take a _ | _, _, .appendL _ a _
  | _, _, .findB _ a _ | _, _, .anyB _ a _ | _, _, .mapB _ a _ | _, _, .foldrB _ a _ _
  | _, _, .tconst a | _, _, .tget a _ | _, _, .tset a _ _
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      have := expr_one_le_cost a; simp only [Expr.cost]; omega

/-- Every query costs at least one step. -/
theorem comp_nq_le_cost : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), c.nq ≤ c.cost
  | _, _, .ret _ => Nat.zero_le _
  | _, _, .bind m k => by
      have := comp_nq_le_cost m; have := comp_nq_le_cost k
      simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega
  | _, _, .ite _ a b | _, _, .caseOpt _ a b | _, _, .caseSum _ a b => by
      have := comp_nq_le_cost a; have := comp_nq_le_cost b
      simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega
  | _, _, .sample _ a | _, _, .query _ a => by
      have := expr_one_le_cost a; simp only [Comp.nq, Comp.cost, Comp.queries]; omega
  | _, _, .iter N s p | _, _, .findM N s p | _, _, .anyM N s p | _, _, .mapM N s p => by
      have := expr_one_le_cost s; have hp := comp_nq_le_cost p; simp only [Comp.nq] at hp
      have := Nat.mul_le_mul_left N (show p.queries (fun _ => 1) (fun _ => 1) ≤ p.cost + 1 by omega)
      simp only [Comp.nq, Comp.cost, Comp.queries]; omega
  | _, _, .consumeFirstM K l p mark => by
      have := expr_one_le_cost l; have hp := comp_nq_le_cost p; simp only [Comp.nq] at hp
      have := Nat.mul_le_mul_left K
        (show p.queries (fun _ => 1) (fun _ => 1) ≤ p.cost + mark.cost + 1 by omega)
      simp only [Comp.nq, Comp.cost, Comp.queries]; omega
  | _, _, .foldM K l _ f => by
      have := expr_one_le_cost l; have hf := comp_nq_le_cost f; simp only [Comp.nq] at hf
      have := Nat.mul_le_mul_left K (show f.queries (fun _ => 1) (fun _ => 1) ≤ f.cost + 1 by omega)
      simp only [Comp.nq, Comp.cost, Comp.queries]; omega

variable {κ' : Type} {G : OracleSpec κ'} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- Reach width at remaining fuel `n`: input bound, `init` growth, and `qFuel - n` handle growths. -/
@[expose] def reachW (R : CostedReduction O I G Cd rIn aIn aOut out) (B qFuel n : Nat) : Nat :=
  B + R.init.cost + R.init.nq * B + (qFuel - n) * (R.handle.cost + R.handle.nq * B)

/-- Reachability predicate: the state fits the fuel-indexed reach width. -/
@[expose] def FitsReach (R : CostedReduction O I G Cd rIn aIn aOut out) (B qFuel n : Nat)
    (s : R.σ.denote) : Prop := R.σ.Fits (reachW R B qFuel n) s

theorem le_reachW (R : CostedReduction O I G Cd rIn aIn aOut out) (B qFuel n : Nat) :
    B ≤ reachW R B qFuel n := by unfold reachW; omega

theorem reachW_succ (R : CostedReduction O I G Cd rIn aIn aOut out) (B qFuel n : Nat)
    (hn : n < qFuel) :
    reachW R B qFuel (n + 1) + R.handle.cost + R.handle.nq * B = reachW R B qFuel n := by
  unfold reachW
  rw [show qFuel - n = (qFuel - (n + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega

/-- Reach width fits the run width whenever `R.totalCost q ≤ c` and `qFuel ≤ q`. -/
theorem reachW_le_runWidth (R : CostedReduction O I G Cd rIn aIn aOut out) (B qFuel n c q : Nat)
    (hT : R.totalCost q ≤ c) (hq : qFuel ≤ q) : reachW R B qFuel n ≤ runWidth c q B := by
  have hnI := comp_nq_le_cost R.init; have hnS := comp_nq_le_cost R.handle
  have hX : R.init.cost + qFuel * R.handle.cost ≤ c := by
    have := Nat.mul_le_mul hq (Nat.le_trans (Nat.le_add_right R.handle.cost Cd.codecCost) (Nat.le_max_right I.uCost _))
    unfold CostedReduction.totalCost at hT; omega
  have hf : (qFuel - n) * (R.handle.cost + R.handle.nq * B) ≤ qFuel * R.handle.cost * (B + 1) := by
    have h1 : R.handle.cost + R.handle.nq * B ≤ R.handle.cost * (B + 1) := by
      have := Nat.mul_le_mul_right B hnS; rw [Nat.mul_add, Nat.mul_one]; omega
    exact (Nat.mul_le_mul (Nat.sub_le _ _) h1).trans_eq (Nat.mul_assoc ..).symm
  have hi : R.init.cost + R.init.nq * B ≤ R.init.cost * (B + 1) := by
    have := Nat.mul_le_mul_right B hnI; rw [Nat.mul_add, Nat.mul_one]; omega
  have hc := Nat.mul_le_mul_right (B + 1) hX
  have hr : (c + 1) * (B + 1) ≤ runWidth c q B := Nat.mul_le_mul_right _ (by omega)
  unfold reachW; rw [Nat.add_mul] at hc; rw [Nat.add_mul, Nat.one_mul] at hr; omega

/-- Every guarded `init` output state fits `reachW … qFuel`. -/
theorem reachInit_fits (hO : OpsSizeHonest O) (hS : SampSizeHonest I.smp) (A : AnsPred I) (B : Nat)
    (hA : ∀ g x y, A g x y → (I.cod g).Fits B y) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (qFuel : Nat) (x : rIn.denote) (hx : rIn.Fits B x) :
    ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), FitsReach R B qFuel qFuel v.2 := fun v hv =>
  Ty.fits_mono (by unfold reachW; simp) _ _
    (Comp.fits_gsupp hO hS A B hA R.init B (.cons x .nil) ⟨hx, trivial⟩ v hv).2

/-- A guarded `handle` step from fuel `n + 1` on a `Q_in`-query lands at fuel `n`. -/
theorem reachStep_fits (hO : OpsSizeHonest O) (hS : SampSizeHonest I.smp) (A : AnsPred I) (B : Nat)
    (hA : ∀ g x y, A g x y → (I.cod g).Fits B y) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (qFuel : Nat) (Q_in : G.Domain → Prop) (hQ : ∀ t, Q_in t → Cd.Q.Fits B (Cd.qenc t)) :
    ∀ n s, n < qFuel → FitsReach R B qFuel (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))),
        FitsReach R B qFuel n v.2 := fun n s hn hs t ht v hv => by
  have h := Comp.fits_gsupp hO hS A B hA R.handle (reachW R B qFuel (n + 1))
    (.cons s (.cons (Cd.qenc t) .nil)) ⟨hs, Ty.fits_mono (le_reachW R B qFuel (n + 1)) _ _ (hQ t ht), trivial⟩ v hv
  unfold FitsReach; exact (reachW_succ R B qFuel n hn) ▸ h.2

end Computational.Proofs.WordRAM.Compile.MacroReach
