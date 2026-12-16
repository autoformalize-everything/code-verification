/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase -- proof-setup: allow-public-import
import Mathlib.Tactic.Linarith

/-! # Cost, size, and query bounds for `compilePureTwoStageRed` -/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open ReductionDsl (Sig Ty Ops Iface GameCodec TwoStageCostedReduction)

namespace Computational.Proofs.ReductionDsl.FsAtomicMacros

section PureMacro

open Computational.Proofs.ReductionDsl.MacroLift (mapTy)

variable {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
  {ι κ : Type} {T : OracleSpec.{0, 0} ι} {G : OracleSpec.{0, 0} κ}
  {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
  {C₁ : GameCodec S₁ G} (C₂ : GameCodec S₂ G)
  (M : PureMacroBundle O₁ O₂ I₁ I₂) {rIn₁ : Ty S₁}
  (R : TwoStageCostedReduction O₁ I₁ G C₁ rIn₁ .unit .bool .unit .unit .bool)
  (hQ : mapTy M.baseTy C₁.Q = C₂.Q) (hR : mapTy M.baseTy C₁.R = C₂.R)

theorem compilePureTwoStageRed_totalCost_le_UB
    (opC : O₁.Op → ℕ) (sC : I₁.smp.Samp → ℕ) (qC : I₁.Tag → ℕ)
    (hOp : ∀ o, (M.opMacro o).cost + 1 ≤ opC o)
    (hSamp : ∀ s, (M.sampMacro s).cost + 2 ≤ sC s)
    (hQuery : ∀ g, (M.queryMacro g).cost + 2 ≤ qC g)
    {cInit cHandlePre cHandlePost cChDone cResume cFin : ℕ}
    (hi : compCostBound opC sC qC R.init ≤ cInit)
    (hpre : compCostBound opC sC qC R.handlePre ≤ cHandlePre)
    (hpost : compCostBound opC sC qC R.handlePost ≤ cHandlePost)
    (hch : compCostBound opC sC qC R.chDone ≤ cChDone)
    (hres : compCostBound opC sC qC R.resume ≤ cResume)
    (hf : compCostBound opC sC qC R.finish ≤ cFin) (q : ℕ) :
    (compilePureTwoStageRed C₂ M R hQ hR).totalCost q ≤
      cInit + q * max I₂.uCost (max cHandlePre cHandlePost + C₂.codecCost) +
        max cChDone cResume + cFin := by
  rcases C₂ with ⟨Q₂, R₂, qenc₂, rdec₂, cc₂⟩
  dsimp only at hQ hR; subst hQ hR
  have hc := fun {Γ t} c => compilePureComp_cost_le M opC sC qC hOp hSamp hQuery (Γ := Γ) (t := t) c
  have h1 := (hc R.init).trans hi
  have h2 := (hc R.handlePre).trans hpre
  have h3 := (hc R.handlePost).trans hpost
  have h4 := (hc R.chDone).trans hch
  have h5 := (hc R.resume).trans hres
  have h6 := (hc R.finish).trans hf
  have hmul := Nat.mul_le_mul_left q
    (max_le_max (le_refl I₂.uCost) (Nat.add_le_add_right (max_le_max h2 h3) cc₂))
  have hmaxC := max_le_max h4 h5
  dsimp only [TwoStageCostedReduction.totalCost, compilePureTwoStageRed, castHandlePre, castResume,
    castHandle]
  omega

theorem compilePureTwoStageRed_size_le_nodes (S_max : ℕ)
    (hOp : ∀ o, (M.opMacro o).size ≤ S_max)
    (hSamp : ∀ s, (M.sampMacro s).size + 1 ≤ S_max)
    (hQuery : ∀ g, (M.queryMacro g).size + 1 ≤ S_max) :
    (compilePureTwoStageRed C₂ M R hQ hR).size ≤ R.size + S_max * R.nodes := by
  rcases C₂ with ⟨Q₂, R₂, qenc₂, rdec₂, cc₂⟩
  dsimp only at hQ hR; subst hQ hR
  have hs := fun {Γ t} c =>
    compilePureComp_size_le_nodes M S_max hOp hSamp hQuery (Γ := Γ) (t := t) c
  have := hs R.init; have := hs R.handlePre; have := hs R.chDone
  have := hs R.resume; have := hs R.handlePost; have := hs R.finish
  dsimp only [TwoStageCostedReduction.size, TwoStageCostedReduction.nodes, compilePureTwoStageRed,
    castHandlePre, castResume, castHandle]
  nlinarith

theorem compilePureTwoStageRed_totalQueries_le
    (w₁ : I₁.Tag → ℕ) (ws₁ : I₁.smp.Samp → ℕ) (w₂ : I₂.Tag → ℕ) (ws₂ : I₂.smp.Samp → ℕ)
    (hSamp : ∀ s, (M.sampMacro s).queries w₂ ws₂ ≤ ws₁ s)
    (hQuery : ∀ g, (M.queryMacro g).queries w₂ ws₂ ≤ w₁ g) (q : ℕ) :
    (compilePureTwoStageRed C₂ M R hQ hR).totalQueries w₂ ws₂ q ≤
      R.totalQueries w₁ ws₁ q := by
  rcases C₂ with ⟨Q₂, R₂, qenc₂, rdec₂, cc₂⟩
  dsimp only at hQ hR; subst hQ hR
  have hq := fun {Γ t} c =>
    compilePureComp_queries_le M w₁ ws₁ w₂ ws₂ hSamp hQuery (Γ := Γ) (t := t) c
  have hi := hq R.init; have hpre := hq R.handlePre; have hpost := hq R.handlePost
  have hch := hq R.chDone; have hres := hq R.resume; have hf := hq R.finish
  have hmul := Nat.mul_le_mul_left q (max_le_max hpre hpost)
  have hmaxC := max_le_max hch hres
  dsimp only [TwoStageCostedReduction.totalQueries, compilePureTwoStageRed, castHandlePre,
    castResume, castHandle]
  omega

end PureMacro

end Computational.Proofs.ReductionDsl.FsAtomicMacros
