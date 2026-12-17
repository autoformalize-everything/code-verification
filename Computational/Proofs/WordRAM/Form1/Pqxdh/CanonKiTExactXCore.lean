/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Form1.SokS

/-!
# Generic `exactX` & `wireEval` Combinators and `kiTComp`/`kiTSupp` (`CanonKiTExactXCore`)
-/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.AtomicLift (compRename)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (exprOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX exprExtra_eq_exprWork)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra foldrX loopX)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns (NonRootSigDdhTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC)
open Computational.Proofs.WordRAM.Form1.SokS (dynX_rename)
open ReductionDsl (Comp Env Expr Iface Ops Sig Var pqAtomicOps pqSigAndDdhIface)
open Set (image)
open SignalPqxdh.Costed (pqAuthSigAndDdhIface)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore

open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Var pqAtomicOps pqAtomicSig
  pqSigAndDdhIface)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open SignalPqxdh.AtomicLift (compRename exprRename)
open Form1.Pqxdh.Link (pqBaseSampFn)

/-! ## 1. Generic `loopX`, `exprExtra`, `wireEval`, & `exactX` Lemmas -/

private theorem sum_map_le_const {α : Type} (f : α → ℕ) (B : ℕ) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ B) → (xs.map f).sum ≤ xs.length * B
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x (by simp)
    have ht := sum_map_le_const f B xs fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem loopX_le_min_mul {α : Type} (K B : ℕ) (xs : List α) (f : α → ℕ)
    (hf : ∀ x ∈ xs.take K, f x ≤ B) : loopX K xs f ≤ min K xs.length * B := by
  have hs := sum_map_le_const f B (xs.take K) hf
  rwa [List.length_take] at hs

theorem loopX_le_mul {α : Type} (K B : ℕ) (xs : List α) (f : α → ℕ)
    (hf : ∀ x ∈ xs.take K, f x ≤ B) : loopX K xs f ≤ K * B :=
  (loopX_le_min_mul K B xs f hf).trans (Nat.mul_le_mul_right B (Nat.min_le_left K xs.length))

private theorem nat_sSup_le_const {S : Set ℕ} {B : ℕ} (h : ∀ v ∈ S, v ≤ B) : sSup S ≤ B := by
  by_cases he : S.Nonempty
  · exact csSup_le he h
  · rw [Set.not_nonempty_iff_eq_empty.mp he, csSup_empty]
    exact Nat.zero_le B

section Generic
variable {S : Sig} {O : Ops S}

private theorem foldrX_zero {α β : Type} (f : α → β → β) (g : α → β → ℕ) (z : β) :
    ∀ (xs : List α), (∀ x a, g x a = 0) → foldrX f g xs z = 0
  | [], _ => rfl
  | x :: xs, hg => by
    change g x (xs.foldr f z) + foldrX f g xs z = 0
    rw [foldrX_zero f g z xs hg, hg]

theorem exprExtra_eq_zero_of_noOp (E : ExtCode O) {Γ t}
    (e : Expr O Γ t) (he : exprOpsB (fun _ => false) e = true) (ρ : Env Γ) :
    exprExtra E e ρ = 0 := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ => simp [exprOpsB] at he
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha => exact iha he ρ
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
    simp only [exprOpsB, Bool.and_eq_true] at he
    simp only [exprExtra, iha he.1 ρ, ihb he.2 ρ]
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    simp only [exprOpsB, Bool.and_eq_true] at he
    simp only [exprExtra, ihc he.1 ρ, iha he.2.1 ρ, ihb he.2.2 ρ, Nat.add_zero, max_self]
  | letE x _ ihx ihb =>
    simp only [exprOpsB, Bool.and_eq_true] at he
    simp only [exprExtra, ihx he.1 ρ, ihb he.2 (.cons (x.eval ρ) ρ)]
  | caseOpt e _ _ ihe ih1 ih2 | caseSum e _ _ ihe ih1 ih2 =>
    simp only [exprOpsB, Bool.and_eq_true] at he
    simp only [exprExtra, ihe he.1 ρ, Nat.zero_add]
    cases e.eval ρ <;> [exact ih1 he.2.1 _; exact ih2 he.2.2 _]
  | findB K l _ ihl ihq | anyB K l _ ihl ihq | mapB K l _ ihl ihq =>
    simp only [exprOpsB, Bool.and_eq_true] at he
    have h0 := loopX_le_mul K 0 (l.eval ρ) _ fun x _ => le_of_eq (ihq he.2 (.cons x ρ))
    simp only [exprExtra, ihl he.1 ρ, Nat.mul_zero] at h0 ⊢
    omega
  | foldrB _ l z _ ihl ihz ihf =>
    simp only [exprOpsB, Bool.and_eq_true] at he
    simp only [exprExtra, ihl he.1 ρ, ihz he.2.1 ρ,
      foldrX_zero _ _ (z.eval ρ) _ fun x a => ihf he.2.2 (.cons x (.cons a ρ))]

section CompLemmas
variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem wireEval_compRename {Γ Δ t} (c : Comp O I Γ t)
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    wireEval (compRename ξ c) ρ' = wireEval c ρ := wireEval_rename c ξ ρ ρ' hρ

section ExactX
variable (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)

private theorem exactX_eq_dynX {Γ t} (c : Comp O I Γ t) (ρ : Env Γ) :
    exactX A E EC c ρ = dynX A ⟨E.opX, EC.sampX, EC.queryX⟩ c ρ := by
  induction c with
  | ret _ => exact exprExtra_eq_exprWork E _ _
  | sample _ _ | query _ _ => simp only [exactX, dynX, exprExtra_eq_exprWork]
  | bind _ _ ih1 ih2 => simp only [exactX, dynX, ih1, ih2]
  | ite _ _ _ ih1 ih2 => simp only [exactX, dynX, exprExtra_eq_exprWork, ih1, ih2]
  | caseOpt e _ _ ih1 ih2 | caseSum e _ _ ih1 ih2 =>
    simp only [exactX, dynX, exprExtra_eq_exprWork]
    cases e.eval ρ <;> [exact congrArg _ (ih1 _); exact congrArg _ (ih2 _)]
  | iter _ _ _ ih | foldM _ _ _ _ ih => simp only [exactX, dynX, exprExtra_eq_exprWork, ih]
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    simp only [exactX, dynX, exprExtra_eq_exprWork, ih, Compile.ExprCompile.loopX]

theorem exactX_compRename {Γ Δ t} (c : Comp O I Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a)
    (ρ : Env Γ) (ρ' : Env Δ) (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) :
    exactX A E EC (compRename ξ c) ρ' = exactX A E EC c ρ := by
  rw [exactX_eq_dynX, exactX_eq_dynX]
  exact dynX_rename A ⟨E.opX, EC.sampX, EC.queryX⟩ c ξ ρ ρ' hρ

theorem exactX_bind_le {Γ t u} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    (ρ : Env Γ) {B₁ B₂ : ℕ} (hc : exactX A E EC c ρ ≤ B₁)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), exactX A E EC k (.cons x ρ) ≤ B₂) :
    exactX A E EC (.bind c k) ρ ≤ B₁ + B₂ :=
  Nat.add_le_add hc (nat_sSup_le_const fun _ ⟨x, hx, h⟩ => h ▸ hk x hx)

theorem exactX_bind_ret {Γ t u} (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) (ρ : Env Γ) :
    exactX A E EC (.bind (.ret e) k) ρ = exprExtra E e ρ + exactX A E EC k (.cons (e.eval ρ) ρ) := by
  change exprExtra E e ρ +
    sSup ((fun x => exactX A E EC k (.cons x ρ)) '' gsupp I A (pure (e.eval ρ))) = _
  have hgs : gsupp I A (pure (e.eval ρ)) = {e.eval ρ} := Set.ext fun _ => by simp [gsupp]
  rw [hgs, Set.image_singleton, csSup_singleton]

theorem exactX_mapM_le {Γ α β} (K : ℕ) (l : Expr O Γ (.list α))
    (f : Comp O I (α :: Γ) β) (ρ : Env Γ) {B : ℕ}
    (hf : ∀ x ∈ (l.eval ρ).take K, exactX A E EC f (.cons x ρ) ≤ B) :
    exactX A E EC (.mapM K l f) ρ ≤ exprExtra E l ρ + K * B :=
  Nat.add_le_add_left (loopX_le_mul K B (l.eval ρ) _ hf) _
end ExactX
end CompLemmas
end Generic

/-! ## 2. `kiTComp` & `kiTSupp` Shorthands -/

@[expose] def kiNRAns (cap : Nat) : AnsPred pqAuthSigAndDdhIface :=
  fun g x y => NonRootSigDdhTag g ∧ keyIndNativeSigDdhAns cap g x y
@[reducible, expose] def kiTComp (w : ℕ) (hw : 0 < w) {Γ t}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) :
    Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) Γ t :=
  reSampC (pqBaseSampFn w hw) (canonKiTruncC tightWidths (pqSigDdhToAuthC c))
@[reducible, expose] def kiTSupp (w : ℕ) (hw : 0 < w) {Γ t}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) (ρ : Env Γ) : Set t.denote :=
  gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
    (kiNRAns keyIndAnsCap) (wireEval (kiTComp w hw c) ρ)

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
