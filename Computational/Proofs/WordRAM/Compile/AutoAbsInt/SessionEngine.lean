/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuery -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.AbsShape -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.DynSites -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Spec -- proof-setup: allow-public-import
import ProofLib.Solvers
meta import ProofLib.Solvers

/-! # `NatRange.Shp` ↔ `AbsVal` Bridge & `renameM`/`reSampC` Invariance (`SessionEngine`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine

open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var liftRen)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred exprFitsW wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat Sat Shp)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)

theorem env_get_cons_zero {S : Sig} {a : Ty S} {Γ : List (Ty S)} (x : a.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get Var.zero = x := rfl

theorem env_get_cons_succ {S : Sig} {a b : Ty S} {Γ : List (Ty S)} (x : a.denote) (ρ : Env Γ)
    (v : Var Γ b) : (Env.cons x ρ).get v.succ = ρ.get v := rfl

theorem sat_ite {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S} {s : Shp t}
    {P : Prop} [Decidable P] {a b : t.denote}
    (ht : P → Sat enc t s a) (hf : ¬ P → Sat enc t s b) :
    Sat enc t s (if P then a else b) := by
  split_ifs with h <;> [exact ht h; exact hf h]

section ShpBridge

variable {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}

@[expose] def shpBaseAbs (S : Sig) (enc : (b : S.Base) → S.den b → List Bool) : BaseAbs S enc where
  Dom := fun _ => Nat × Nat
  bot := fun _ => (0, 0)
  join := fun _ a b => (max a.1 b.1, max a.2 b.2)
  sub := fun _ a b => (a.1 - b.1, a.2 - b.2)
  addMul := fun _ a n d => (a.1 + n * d.1, a.2 + n * d.2)
  Le := fun _ a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2
  encCap := fun _ a => a.2
  Sat := fun b a v => S.sz b v ≤ a.1 ∧ (enc b v).length ≤ a.2
  le_refl := fun _ _ => ⟨le_rfl, le_rfl⟩
  le_trans := fun _ _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_join_left := fun _ _ _ => ⟨le_max_left _ _, le_max_left _ _⟩
  le_join_right := fun _ _ _ => ⟨le_max_right _ _, le_max_right _ _⟩
  addMul_mono := fun _ _ _ _ _ h => ⟨by bound_solve, by bound_solve⟩
  le_addMul := fun _ _ _ _ => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  sat_mono := fun _ _ _ _ h hv => ⟨hv.1.trans h.1, hv.2.trans h.2⟩
  enc_le := fun _ _ _ hv => hv.2

@[expose] def absValOfShp : (t : Ty S) → Shp t → AbsVal (shpBaseAbs S enc) t
  | .base _, s => s | .unit, _ => () | .bool, _ => .top | .nat, n => ⟨n, false⟩
  | .opt t, s => (.any, absValOfShp t s)
  | .prod t u, s => (absValOfShp t s.1, absValOfShp u s.2)
  | .sum t u, s => (.any, absValOfShp t s.1, absValOfShp u s.2)
  | .list t, s => (s.1, absValOfShp t s.2) | .tbl t, s => absValOfShp t s

@[expose] def absEnvOfAEnv : {Γ : List (Ty S)} → AEnv Γ → AbsEnv (shpBaseAbs S enc) Γ
  | [], .nil => .nil
  | t :: _, .cons s ε => .cons (absValOfShp t s) (absEnvOfAEnv ε)

theorem sat_absValOfShp_of_natRange (w : Nat) :
    ∀ (t : Ty S) (s : Shp t) (v : t.denote),
      Sat enc t s v → AbsVal.Sat (shpBaseAbs S enc) w t (absValOfShp (enc := enc) t s) v
  | .base _, _, _, h | .nat, _, _, h => h
  | .unit, _, _, _ | .bool, _, _, _ | .opt _, _, none, _ => trivial
  | .opt t, s, some x, h => sat_absValOfShp_of_natRange w t s x h
  | .prod t u, s, v, h =>
      ⟨sat_absValOfShp_of_natRange w t s.1 v.1 h.1, sat_absValOfShp_of_natRange w u s.2 v.2 h.2⟩
  | .sum t _, s, .inl x, h => sat_absValOfShp_of_natRange w t s.1 x h
  | .sum _ u, s, .inr y, h => sat_absValOfShp_of_natRange w u s.2 y h
  | .list t, s, _, h => ⟨h.1, fun x hx => sat_absValOfShp_of_natRange w t s.2 x (h.2 x hx)⟩
  | .tbl t, s, m, h => fun i _ => sat_absValOfShp_of_natRange w t s (m i) (h i)

theorem natRange_of_sat_absValOfShp (w : Nat) :
    ∀ (t : Ty S) (s : Shp t) (v : t.denote),
      t.NoTbl → AbsVal.Sat (shpBaseAbs S enc) w t (absValOfShp (enc := enc) t s) v → Sat enc t s v
  | .base _, _, _, _, h | .nat, _, _, _, h => h
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .opt _, _, none, _, _ => trivial
  | .opt t, s, some x, ht, h => natRange_of_sat_absValOfShp w t s x ht h
  | .prod t u, s, v, ht, h =>
      ⟨natRange_of_sat_absValOfShp w t s.1 v.1 ht.1 h.1,
       natRange_of_sat_absValOfShp w u s.2 v.2 ht.2 h.2⟩
  | .sum t _, s, .inl x, ht, h => natRange_of_sat_absValOfShp w t s.1 x ht.1 h
  | .sum _ u, s, .inr y, ht, h => natRange_of_sat_absValOfShp w u s.2 y ht.2 h
  | .list t, s, _, ht, h =>
      ⟨h.1, fun x hx => natRange_of_sat_absValOfShp w t s.2 x ht (h.2 x hx)⟩
  | .tbl _, _, _, ht, _ => nomatch ht

theorem sat_absEnvOfAEnv_of_envSat (w : Nat) :
    ∀ {Γ : List (Ty S)} (ε : AEnv Γ) (ρ : Env Γ),
      EnvSat enc ε ρ → AbsEnv.Sat (shpBaseAbs S enc) w (absEnvOfAEnv (enc := enc) ε) ρ
  | [], .nil, .nil, _ => trivial
  | t :: _, .cons s ε, .cons v ρ, h =>
      ⟨sat_absValOfShp_of_natRange w t s v h.1, sat_absEnvOfAEnv_of_envSat w ε ρ h.2⟩

end ShpBridge

section RenameInvariance

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem env_liftRen {Γ Δ : List (Ty S)} {a : Ty S}
    {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {ρ : Env Γ} {ρ' : Env Δ}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) (x : a.denote) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), (Env.cons x ρ').get (liftRen ξ v) = (Env.cons x ρ).get v
  | _, .zero => rfl
  | _, .succ v => hξ v

private theorem env_liftRen2 {Γ Δ : List (Ty S)} {a b : Ty S}
    {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {ρ : Env Γ} {ρ' : Env Δ}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) (x : a.denote) (y : b.denote) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u),
      (Env.cons x (.cons y ρ')).get (liftRen (liftRen ξ) v) = (Env.cons x (.cons y ρ)).get v :=
  env_liftRen (env_liftRen hξ y) x

theorem exprFitsW_renameM (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      (exprFitsW w enc (e.renameM ξ) ρ' ↔ exprFitsW w enc e ρ) := by
  intro Γ t e
  induction e with
  | ite c _ _ ihc iha ihb =>
    intro Δ ξ ρ ρ' hξ
    simp only [Expr.renameM, exprFitsW, Expr.renameM_eval c hξ, ihc _ _ _ hξ]
    cases c.eval ρ <;> simp [iha _ _ _ hξ, ihb _ _ _ hξ]
  | caseOpt e _ _ ihe ihn ihs =>
    intro Δ ξ ρ ρ' hξ
    simp only [Expr.renameM, exprFitsW, Expr.renameM_eval e hξ, ihe _ _ _ hξ]
    cases e.eval ρ <;> simp [ihn _ _ _ hξ, fun x => ihs _ _ _ (env_liftRen hξ x)]
  | caseSum e _ _ ihe ihl ihr =>
    intro Δ ξ ρ ρ' hξ
    simp only [Expr.renameM, exprFitsW, Expr.renameM_eval e hξ, ihe _ _ _ hξ]
    cases e.eval ρ <;> simp [fun x => ihl _ _ _ (env_liftRen hξ x), fun y => ihr _ _ _ (env_liftRen hξ y)]
  | letE _ _ ihe ihb =>
    intro Δ ξ ρ ρ' hξ
    simp only [Expr.renameM, exprFitsW, Expr.renameM_eval _ hξ, ihe _ _ _ hξ, ihb _ _ _ (env_liftRen hξ _)]
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
    intro Δ ξ ρ ρ' hξ
    simp only [Expr.renameM, exprFitsW, Expr.renameM_eval _ hξ, ihl _ _ _ hξ,
      fun x => ihp _ _ _ (env_liftRen hξ x)]
  | foldrB _ _ _ f ihl ihz ihf =>
    intro Δ ξ ρ ρ' hξ
    simp only [Expr.renameM, exprFitsW, Expr.renameM_eval _ hξ, ihl _ _ _ hξ, ihz _ _ _ hξ,
      fun y acc => Expr.renameM_eval f (env_liftRen2 hξ y acc),
      fun y acc => ihf _ _ _ (env_liftRen2 hξ y acc)]
  | _ =>
    intro Δ ξ ρ ρ' hξ
    have hev : ∀ {u} (e' : Expr O _ u), (e'.renameM ξ).eval ρ' = e'.eval ρ :=
      fun e' => Expr.renameM_eval e' hξ
    simp only [Expr.renameM, exprFitsW, hev]
    repeat (first | exact Iff.rfl | refine and_congr ?_ ?_ | refine forall_congr' fun _ => ?_
                  | refine imp_congr_right fun _ => ?_ | solve_by_elim)

theorem exprWork_renameM (wf : (o : O.Op) → (O.dom o).denote → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      exprWork wf (e.renameM ξ) ρ' = exprWork wf e ρ := by
  intro Γ t e
  induction e with
  | caseOpt e _ _ ihe ihn ihs =>
    intro Δ ξ ρ ρ' hξ
    simp only [Expr.renameM, exprWork, Expr.renameM_eval e hξ, ihe _ _ _ hξ]
    cases e.eval ρ <;> simp [ihn _ _ _ hξ, fun x => ihs _ _ _ (env_liftRen hξ x)]
  | caseSum e _ _ ihe ihl ihr =>
    intro Δ ξ ρ ρ' hξ
    simp only [Expr.renameM, exprWork, Expr.renameM_eval e hξ, ihe _ _ _ hξ]
    cases e.eval ρ <;> simp [fun x => ihl _ _ _ (env_liftRen hξ x), fun y => ihr _ _ _ (env_liftRen hξ y)]
  | letE _ _ ihe ihb =>
    intro Δ ξ ρ ρ' hξ
    simp only [Expr.renameM, exprWork, Expr.renameM_eval _ hξ, ihe _ _ _ hξ, ihb _ _ _ (env_liftRen hξ _)]
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
    intro Δ ξ ρ ρ' hξ
    simp only [Expr.renameM, exprWork, Expr.renameM_eval _ hξ, ihl _ _ _ hξ,
      fun x => ihp _ _ _ (env_liftRen hξ x)]
  | foldrB _ _ _ f ihl ihz ihf =>
    intro Δ ξ ρ ρ' hξ
    simp only [Expr.renameM, exprWork, Expr.renameM_eval _ hξ, ihl _ _ _ hξ, ihz _ _ _ hξ,
      fun y acc => Expr.renameM_eval f (env_liftRen2 hξ y acc),
      fun y acc => ihf _ _ _ (env_liftRen2 hξ y acc)]
  | _ =>
    intro Δ ξ ρ ρ' hξ
    have hev : ∀ {u} (e' : Expr O _ u), (e'.renameM ξ).eval ρ' = e'.eval ρ :=
      fun e' => Expr.renameM_eval e' hξ
    simp only [Expr.renameM, exprWork, hev]
    repeat (first | rfl | refine congrArg₂ (· + ·) ?_ ?_ | refine congrArg₂ max ?_ ?_ | solve_by_elim)

theorem wireEval_renameM :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      wireEval (c.renameM ξ) ρ' = wireEval c ρ := by
  intro Γ t c
  induction c with
  | ret e | sample _ e | query _ e =>
    intro _ _ _ _ hξ; dsimp only [Comp.renameM, wireEval]; rw [Expr.renameM_eval e hξ]
  | bind _ _ ihc ihk =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, wireEval, ihc _ _ _ hξ]
    exact bind_congr fun x => ihk _ _ _ (env_liftRen hξ x)
  | ite _ _ _ ihc ihd =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, wireEval, Expr.renameM_eval _ hξ, ihc _ _ _ hξ, ihd _ _ _ hξ]
  | caseOpt e _ _ ihn ihs =>
    intro _ ξ ρ ρ' hξ; simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
    cases e.eval ρ <;> simp [ihn _ _ _ hξ, fun x => ihs _ _ _ (env_liftRen hξ x)]
  | caseSum e _ _ ihl ihr =>
    intro _ ξ ρ ρ' hξ; simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
    cases e.eval ρ <;> simp [fun x => ihl _ _ _ (env_liftRen hξ x), fun y => ihr _ _ _ (env_liftRen hξ y)]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, wireEval, Expr.renameM_eval _ hξ, fun x => ih _ _ _ (env_liftRen hξ x)]
  | consumeFirstM _ _ _ mk ihp =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, wireEval, Expr.renameM_eval _ hξ,
      fun x => ihp _ _ _ (env_liftRen hξ x), fun x => Expr.renameM_eval mk (env_liftRen hξ x)]
  | foldM _ _ _ _ ihf =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, wireEval, Expr.renameM_eval _ hξ,
      fun x acc => ihf _ _ _ (env_liftRen2 hξ x acc)]

theorem compFitsW_renameM (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      (compFitsW w enc A (c.renameM ξ) ρ' ↔ compFitsW w enc A c ρ) := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ | query _ _ =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, compFitsW, Expr.renameM_eval _ hξ, exprFitsW_renameM w enc _ _ _ _ hξ]
  | bind c _ ihc ihk =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, compFitsW, wireEval_renameM c _ _ _ hξ, ihc _ _ _ hξ,
      fun x => ihk _ _ _ (env_liftRen hξ x)]
  | ite b _ _ ihc ihd =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, compFitsW, Expr.renameM_eval b hξ, exprFitsW_renameM w enc b _ _ _ hξ]
    cases b.eval ρ <;> simp [ihc _ _ _ hξ, ihd _ _ _ hξ]
  | caseOpt e _ _ ihn ihs =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, compFitsW, Expr.renameM_eval e hξ, exprFitsW_renameM w enc e _ _ _ hξ]
    cases e.eval ρ <;> simp [ihn _ _ _ hξ, fun x => ihs _ _ _ (env_liftRen hξ x)]
  | caseSum e _ _ ihl ihr =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, compFitsW, Expr.renameM_eval e hξ, exprFitsW_renameM w enc e _ _ _ hξ]
    cases e.eval ρ <;> simp [fun x => ihl _ _ _ (env_liftRen hξ x), fun y => ihr _ _ _ (env_liftRen hξ y)]
  | iter _ _ body ih =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, compFitsW, Expr.renameM_eval _ hξ, exprFitsW_renameM w enc _ _ _ _ hξ,
      fun a => wireEval_renameM body _ _ _ (env_liftRen hξ a), fun a => ih _ _ _ (env_liftRen hξ a)]
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, compFitsW, Expr.renameM_eval _ hξ, exprFitsW_renameM w enc _ _ _ _ hξ,
      fun x => ih _ _ _ (env_liftRen hξ x)]
  | consumeFirstM _ _ _ mk ihp =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, compFitsW, Expr.renameM_eval _ hξ, exprFitsW_renameM w enc _ _ _ _ hξ,
      fun x => ihp _ _ _ (env_liftRen hξ x), fun x => exprFitsW_renameM w enc mk _ _ _ (env_liftRen hξ x)]
  | foldM _ _ _ f ihf =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, compFitsW, Expr.renameM_eval _ hξ, exprFitsW_renameM w enc _ _ _ _ hξ,
      fun x acc => wireEval_renameM f _ _ _ (env_liftRen2 hξ x acc),
      fun x acc => ihf _ _ _ (env_liftRen2 hξ x acc)]

theorem dynX_renameM (A : AnsPred I) (W : SiteD O I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      dynX A W (c.renameM ξ) ρ' = dynX A W c ρ := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ | query _ _ =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, dynX, Expr.renameM_eval _ hξ, exprWork_renameM W.f _ _ _ _ hξ]
  | bind c _ ihc ihk =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, dynX, wireEval_renameM c _ _ _ hξ, ihc _ _ _ hξ,
      fun x => ihk _ _ _ (env_liftRen hξ x)]
  | ite _ _ _ ihc ihd =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, dynX, Expr.renameM_eval _ hξ, exprWork_renameM W.f _ _ _ _ hξ,
      ihc _ _ _ hξ, ihd _ _ _ hξ]
  | caseOpt e _ _ ihn ihs =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, dynX, Expr.renameM_eval e hξ, exprWork_renameM W.f e _ _ _ hξ]
    cases e.eval ρ <;> simp [ihn _ _ _ hξ, fun x => ihs _ _ _ (env_liftRen hξ x)]
  | caseSum e _ _ ihl ihr =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, dynX, Expr.renameM_eval e hξ, exprWork_renameM W.f e _ _ _ hξ]
    cases e.eval ρ <;> simp [fun x => ihl _ _ _ (env_liftRen hξ x), fun y => ihr _ _ _ (env_liftRen hξ y)]
  | iter _ _ body ih =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, dynX, Expr.renameM_eval _ hξ, exprWork_renameM W.f _ _ _ _ hξ,
      fun a => wireEval_renameM body _ _ _ (env_liftRen hξ a), fun a => ih _ _ _ (env_liftRen hξ a)]
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, dynX, Expr.renameM_eval _ hξ, exprWork_renameM W.f _ _ _ _ hξ,
      fun x => ih _ _ _ (env_liftRen hξ x)]
  | consumeFirstM _ _ _ mk ihp =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, dynX, Expr.renameM_eval _ hξ, exprWork_renameM W.f _ _ _ _ hξ,
      fun x => ihp _ _ _ (env_liftRen hξ x), fun x => exprWork_renameM W.f mk _ _ _ (env_liftRen hξ x)]
  | foldM _ _ _ f ihf =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, dynX, Expr.renameM_eval _ hξ, exprWork_renameM W.f _ _ _ _ hξ,
      fun x acc => wireEval_renameM f _ _ _ (env_liftRen2 hξ x acc),
      fun x acc => ihf _ _ _ (env_liftRen2 hξ x acc)]

theorem compQFit_renameM (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) {Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      (compQFit A Q (c.renameM ξ) ρ' ↔ compQFit A Q c ρ) := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ | query _ _ =>
    intro _ _ _ _ hξ; simp only [Comp.renameM, compQFit, Expr.renameM_eval _ hξ]
  | bind c _ ihc ihk =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, compQFit, wireEval_renameM c _ _ _ hξ, ihc _ _ _ hξ,
      fun x => ihk _ _ _ (env_liftRen hξ x)]
  | ite b _ _ ihc ihd =>
    intro _ ξ ρ ρ' hξ; simp only [Comp.renameM, compQFit, Expr.renameM_eval b hξ]
    cases b.eval ρ <;> simp [ihc _ _ _ hξ, ihd _ _ _ hξ]
  | caseOpt e _ _ ihn ihs =>
    intro _ ξ ρ ρ' hξ; simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ]
    cases e.eval ρ <;> simp [ihn _ _ _ hξ, fun x => ihs _ _ _ (env_liftRen hξ x)]
  | caseSum e _ _ ihl ihr =>
    intro _ ξ ρ ρ' hξ; simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ]
    cases e.eval ρ <;> simp [fun x => ihl _ _ _ (env_liftRen hξ x), fun y => ihr _ _ _ (env_liftRen hξ y)]
  | iter _ _ body ih =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, compQFit, Expr.renameM_eval _ hξ,
      fun a => wireEval_renameM body _ _ _ (env_liftRen hξ a), fun a => ih _ _ _ (env_liftRen hξ a)]
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, compQFit, Expr.renameM_eval _ hξ, fun x => ih _ _ _ (env_liftRen hξ x)]
  | foldM _ _ _ f ihf =>
    intro _ ξ ρ ρ' hξ
    simp only [Comp.renameM, compQFit, Expr.renameM_eval _ hξ,
      fun x acc => wireEval_renameM f _ _ _ (env_liftRen2 hξ x acc),
      fun x acc => ihf _ _ _ (env_liftRen2 hξ x acc)]

theorem reSampC_renameM (f : SampFn I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ := by
  intro Γ Δ t ξ c; revert Δ
  induction c <;> intro Δ ξ <;> simp only [Comp.renameM, reSampC, *] <;> rfl

end RenameInvariance

end Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine
