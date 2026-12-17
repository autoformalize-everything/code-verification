/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
import ProofLib.Solvers
meta import ProofLib.Solvers

/-! # Guard-only `exactX` bound (`CompXBExactV`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompXBExactV

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX SitesOK)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem loopX_le {α : Type} (K M : Nat) (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs.take K, f x ≤ M) : ExprCompile.loopX K xs f ≤ K * M := by
  have hsum : ∀ (ys : List α), (∀ x ∈ ys, f x ≤ M) → (ys.map f).sum ≤ ys.length * M := by
    intro ys hys; induction ys with
    | nil => simp
    | cons y ys ih =>
      have := hys y (by simp); have := ih fun x hx => hys x (by simp [hx])
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; bound_solve
  exact (hsum _ h).trans (Nat.mul_le_mul_right M (List.length_take_le K xs))

theorem exactX_le_compSumR (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) (w : SiteW O I)
    (R : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop)
    (hec : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), R e ρ →
      exprExtra E e ρ ≤ w.e e)
    (hsc : ∀ s {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ), R e ρ →
      EC.sampX s (e.eval ρ) ≤ w.s s)
    (hqc : ∀ g {Γ : List (Ty S)} (e : Expr O Γ (I.dom g)) (ρ : Env Γ), R e ρ →
      EC.queryX g (e.eval ρ) ≤ w.q g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      SitesOK A R cm ρ → exactX A E EC cm ρ ≤ compSum w cm := by
  intro Γ t cm; induction cm with
  | ret e => intro ρ hR; exact hec e ρ hR
  | bind _ _ ihc ihk =>
    intro ρ hR
    exact Nat.add_le_add (ihc ρ hR.1) (csSup_le' (by rintro _ ⟨x, hx, rfl⟩; exact ihk _ (hR.2 x hx)))
  | ite b c d ihc ihd =>
    intro ρ hR; have := hec b ρ hR.1
    simp only [exactX, compSum]; split
    · next ht => have := ihc ρ (hR.2.1 ht); bound_solve
    · next hf => have := ihd ρ (hR.2.2 (by simpa using hf)); bound_solve
  | caseOpt e n s ihn ihs =>
    intro ρ ⟨h1, h2⟩; have := hec e ρ h1; simp only [exactX, compSum]
    revert h2; cases e.eval ρ with
    | none => intro h2; have := ihn ρ h2; simp only [Option.elim]; bound_solve
    | some v => intro h2; have := ihs (.cons v ρ) h2; simp only [Option.elim]; bound_solve
  | caseSum e l r ihl ihr =>
    intro ρ ⟨h1, h2⟩; have := hec e ρ h1; simp only [exactX, compSum]
    revert h2; cases e.eval ρ with
    | inl a => intro h2; have := ihl (.cons a ρ) h2; simp only [Sum.elim]; bound_solve
    | inr b => intro h2; have := ihr (.cons b ρ) h2; simp only [Sum.elim]; bound_solve
  | sample s e => intro ρ hR; exact Nat.add_le_add (hec e ρ hR) (hsc s e ρ hR)
  | query g e => intro ρ hR; exact Nat.add_le_add (hec e ρ hR) (hqc g e ρ hR)
  | iter n e _ ih =>
    intro ρ hR; exact Nat.add_le_add (hec e ρ hR.1)
      (Nat.mul_le_mul_left n (csSup_le' (by rintro _ ⟨k, hk, a, ha, rfl⟩; exact ih _ (hR.2 k hk a ha))))
  | findM K l _ ih | anyM K l _ ih | mapM K l _ ih =>
    intro ρ hR; exact Nat.add_le_add (hec l ρ hR.1) (loopX_le K _ _ _ fun x hx => ih _ (hR.2 x hx))
  | consumeFirstM K l _ mk ih =>
    intro ρ hR; exact Nat.add_le_add (hec l ρ hR.1)
      (loopX_le K _ _ _ fun x hx => Nat.add_le_add (ih _ (hR.2 x hx).1) (hec mk _ (hR.2 x hx).2))
  | foldM K l z _ ih =>
    intro ρ hR; exact Nat.add_le_add (Nat.add_le_add (hec l ρ hR.1) (hec z ρ hR.2.1))
      (Nat.mul_le_mul_left K (csSup_le' (by rintro _ ⟨k, hk, x, hx, a, ha, rfl⟩; exact ih _ (hR.2.2 k hk x hx a ha))))

end Computational.Proofs.WordRAM.Compile.CompXBExactV
